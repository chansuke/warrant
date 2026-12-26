//! Drives `scripts/agent-loop` in a repository of its own, with agents, a
//! judge and a build that follow a script instead of the real ones. No model
//! is called.
#![expect(clippy::disallowed_methods, reason = "these tests start the loop, git and the warrant binary")]

use std::fs;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const CONFINED: &str = "echo confined";
const OK: &str = "echo '(conform :status ok)'";

/// Runs the next step of its kind: `$FAKE/author-1`, then `author-2`, ...
/// A step that is missing fails with an exit code no test expects.
const STEP: &str = r#"
step() {
  n=$(($(cat "$FAKE/$1.count" 2>/dev/null || echo 0) + 1))
  echo $n >"$FAKE/$1.count"
  env | grep -E '^(GH_|GITHUB_|SSH_AUTH)' >>"$FAKE/auth" || true
  [ "$1" = conform ] || env | cut -d= -f1 >>"$FAKE/agent.env"
  [ -f "$FAKE/$1-$n" ] || exit 77
  . "$FAKE/$1-$n"
}
"#;

const CODEX: &str = r#"
echo "$@" >>"$FAKE/codex.args"
env | cut -d= -f1 >>"$FAKE/agent.env"
echo "$1 $HOME $CODEX_HOME" >>"$FAKE/codex.home"
echo "$1 $(cd "$HOME" && find . -mindepth 1 | sort | tr '\n' ' ')" >>"$FAKE/codex.home.files"
if [ "$1" = sandbox ]; then echo "$PATH" >>"$FAKE/probe.path"; . "$FAKE/probe"; exit; fi
while [ $# -gt 0 ]; do
  case $1 in -C) work=$2 ;; -o) answer=$2 ;; esac
  shift
done
cd "$work"
if [ "$AUTHOR" = codex ]; then step author; else step review >"$answer"; fi
"#;

const CLAUDE: &str = r#"
echo "$@" >>"$FAKE/claude.args"
if [ "$AUTHOR" = claude ]; then step author; else step review; fi
"#;

const CARGO: &str = r#"
while [ $# -gt 0 ]; do
  [ "$1" = --target-dir ] && target=$2
  shift
done
mkdir -p "$target/release"
cp "$FAKE/warrant" "$target/release/warrant"
"#;

const WARRANT: &str = r#"
if [ "$1" = check ]; then echo '(check)'; [ ! -f "$FAKE/bad-spec" ]; exit; fi
if [ "$1" = fmt ]; then exec "$REAL_WARRANT" "$@"; fi
cat "$2" >>"$FAKE/judged-spec"
cat "$3" >>"$FAKE/judged"
step conform
"#;

struct World {
    dir: PathBuf,
    author: &'static str,
}

struct Out {
    code: i32,
    stdout: String,
}

/// A fake finds its files by a path in its text, because the loop starts the
/// agents with an environment of its own.
fn script(path: &Path, fake: &Path, body: &str) {
    let head = format!("FAKE='{}'\nREAL_WARRANT='{}'\nAUTHOR=$(cat \"$FAKE/agent\")", fake.display(), env!("CARGO_BIN_EXE_warrant"));
    fs::write(path, format!("#!/usr/bin/env bash\n{}\n{}\n{}\n", head, STEP, body)).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

impl World {
    fn new(name: &str) -> World {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("agent-loop").join(name);
        if dir.exists() {
            // A test may have left a directory nobody can list.
            assert!(Command::new("chmod").args(["-R", "u+rwX"]).arg(&dir).status().unwrap().success());
            fs::remove_dir_all(&dir).unwrap();
        }
        for sub in ["repo/scripts", "repo/docs", "repo/examples", "bin", "fake", "home"] {
            fs::create_dir_all(dir.join(sub)).unwrap();
        }
        fs::copy("scripts/agent-loop", dir.join("repo/scripts/agent-loop")).unwrap();
        fs::write(dir.join("repo/docs/agent-guide.md"), "the guide\n").unwrap();
        fs::write(dir.join("repo/examples/x.spec.wrt"), "the spec\n").unwrap();
        for (name, body) in [("codex", CODEX), ("claude", CLAUDE), ("cargo", CARGO), ("z3", "")] {
            script(&dir.join("bin").join(name), &dir.join("fake"), body);
        }
        script(&dir.join("fake/warrant"), &dir.join("fake"), WARRANT);
        let w = World { dir, author: "codex" };
        w.fake("probe", CONFINED);
        w.git(&["init", "-q", "-b", "main"]);
        w.commit();
        w
    }

    fn git(&self, args: &[&str]) {
        let identity = ["-c", "user.name=test", "-c", "user.email=test@localhost", "-c", "commit.gpgsign=false"];
        let done = Command::new("git").current_dir(self.dir.join("repo")).args(identity).args(args).status();
        assert!(done.unwrap().success(), "git {:?}", args);
    }

    fn commit(&self) {
        self.git(&["add", "-A"]);
        self.git(&["commit", "-q", "--no-verify", "-m", "base"]);
    }

    fn fake(&self, name: &str, text: &str) {
        fs::write(self.dir.join("fake").join(name), text).unwrap();
    }

    /// The steps of one kind, in order.
    fn steps(&self, kind: &str, steps: &[&str]) {
        for (i, s) in steps.iter().enumerate() {
            self.fake(&format!("{}-{}", kind, i + 1), s);
        }
    }

    /// What a fake wrote, or what the loop kept in its own directory.
    fn read(&self, path: &str) -> String {
        fs::read_to_string(self.dir.join(path)).unwrap_or_default()
    }

    fn command(&self, args: &[&str]) -> Command {
        self.fake("agent", self.author);
        let path = format!("{}:{}", self.dir.join("bin").display(), std::env::var("PATH").unwrap());
        let mut c = Command::new(self.dir.join("repo/scripts/agent-loop"));
        c.current_dir(self.dir.join("repo"))
            .args(["examples/x.spec.wrt", "--author", self.author, "--out"])
            .arg(self.dir.join("out"))
            .args(args)
            .env("CI", "1")
            .env("PATH", path)
            .env("HOME", self.dir.join("home"))
            .env_remove("CODEX_HOME")
            .envs([
                ("GITHUB_WORKSPACE", "set in CI"),
                ("CODEX_EXEC_SERVER_URL", "none"),
                ("BASH_ENV", "/dev/null"),
                ("GH_TOKEN", "t"),
                ("GITHUB_TOKEN", "t"),
                ("SSH_AUTH_SOCK", "s"),
            ]);
        c
    }

    fn run(&self, args: &[&str]) -> Out {
        let o = self.command(args).output().expect("run scripts/agent-loop");
        let stdout = String::from_utf8(o.stdout).unwrap();
        if let Err(e) = warrant::sexp::parse_output(&stdout) {
            panic!("stdout is not S-expressions ({}): {}", e.to_sexp(), stdout);
        }
        let code = o.status.code().unwrap_or(-1);
        assert_ne!(code, 77, "{}", stdout);
        eprintln!("{}", String::from_utf8_lossy(&o.stderr));
        Out { code, stdout }
    }
}

#[test]
fn every_failure_goes_back_to_the_author_until_judge_and_reviewer_accept() {
    let w = World::new("accepts");
    w.steps(
        "author",
        &["echo one >x.impl.wrt", "echo two >x.impl.wrt", "echo three >x.impl.wrt", "echo four >x.impl.wrt", "echo five >x.impl.wrt"],
    );
    w.steps(
        "conform",
        &[
            "echo '(conform :status failed :why \"first\" :ms 0.25)'; exit 1",
            "echo '(error :kind parse :file \"x.impl.wrt\" :msg \"second\")'; exit 2",
            "echo '(conform :status over-budget :why \"third\")'; exit 3",
            OK,
            OK,
        ],
    );
    w.steps("review", &[r#"printf 'a "quoted" \\ problem\nVERDICT: fix\n'"#, "echo 'Nothing. VERDICT: fix'; echo 'VERDICT: ok'; echo"]);
    let o = w.run(&[]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.stdout.contains("(result :status accepted :runs 7 "), "{}", o.stdout);
    assert!(o.stdout.contains(r#":verdict fix :text "a \"quoted\" \\ problem\nVERDICT: fix")"#), "{}", o.stdout);
    assert_eq!(w.read("out/record.sexp"), o.stdout);
    assert_eq!(w.read("out/accepted/x.impl.wrt"), "five\n");
    assert_eq!(w.read("fake/judged"), "one\ntwo\nthree\nfour\nfive\n", "each attempt is judged, the last one too");
    for (run, want) in [(2, "first"), (3, "second"), (4, "third"), (6, r#"a "quoted" \ problem"#)] {
        let prompt = w.read(&format!("out/runs/{}/prompt.md", run));
        assert!(prompt.contains(want) && prompt.contains("holds your last attempt"), "{}: {}", run, prompt);
    }
    let review = w.read("out/runs/7/prompt.md");
    assert!(["the guide", "the spec", "five", "(conform :status ok)"].iter().all(|s| review.contains(s)), "{}", review);
    assert_eq!(w.read("fake/auth"), "", "nothing the loop starts sees the means to write to GitHub");
}

#[test]
fn an_attempt_that_touches_another_file_is_thrown_away() {
    let w = World::new("files");
    w.steps(
        "author",
        &[
            "echo good >x.impl.wrt",
            "echo bad >x.impl.wrt; rm -f x.spec.wrt; echo weak >x.spec.wrt",
            "echo bad >x.impl.wrt; echo more >.hidden",
            "rm x.impl.wrt; ln -s guide.md x.impl.wrt",
            "echo bad >x.impl.wrt; rm -f guide.md",
            "cat x.impl.wrt x.spec.wrt guide.md >all; mv all x.impl.wrt",
        ],
    );
    w.steps("conform", &["echo '(conform :status failed)'; exit 1", OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&[]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    for want in ["changed: x.spec.wrt", "unexpected file: .hidden", "not a regular file: x.impl.wrt", "not a regular file: guide.md"] {
        assert!(o.stdout.contains(&format!(":files \"{}\"", want)), "{}: {}", want, o.stdout);
    }
    assert!(w.read("out/runs/3/prompt.md").contains("changed: x.spec.wrt"));
    // The sixth run started again from the first attempt and whole files.
    assert_eq!(w.read("fake/judged"), "good\ngood\nthe spec\nthe guide\n");
}

/// A Codex sandbox that is killed leaves the empty directories it had put
/// in the place of files it protects.
#[test]
fn what_a_killed_codex_sandbox_leaves_is_not_the_work_of_the_author() {
    let w = World::new("leftovers");
    w.steps(
        "author",
        &[
            "echo bad >x.impl.wrt; mkdir .git .codex; echo x >.git/config",
            "echo bad >x.impl.wrt; ln -s ../tmp .aws",
            "echo bad >x.impl.wrt; mkdir other",
            "echo good >x.impl.wrt; mkdir .git .codex .aws .agents",
        ],
    );
    w.steps("conform", &[OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&[]);
    assert_eq!((o.code, w.read("fake/judged").as_str()), (0, "good\n"), "{}", o.stdout);
    for want in ["unexpected file: .git\\nunexpected file: .git/config", "unexpected file: .aws", "unexpected file: other"] {
        assert!(o.stdout.contains(&format!(":files \"{}\"", want)), "{}: {}", want, o.stdout);
    }
    assert!(w.read("out/runs/5/prompt.md").contains("You have no tools"), "the reviewer is told that it has no tools");
}

#[test]
fn the_loop_rejects_at_the_limit_of_runs_or_of_time() {
    let w = World::new("runs");
    w.steps("author", &["echo one >x.impl.wrt", "echo two >x.impl.wrt"]);
    w.steps("conform", &["echo '(conform :status failed)'; exit 1", OK]);
    let o = w.run(&["--max-runs", "2"]);
    // The judge accepted the last attempt, but no run is left to review it.
    assert_eq!((o.code, o.stdout.contains("(result :status rejected :runs 2 ")), (1, true), "{}", o.stdout);
    assert!(!w.dir.join("out/accepted").exists());

    let w = World::new("time");
    w.steps("author", &["echo one >x.impl.wrt; exec sleep 30"]);
    let o = w.run(&["--timeout-s", "1"]);
    assert_eq!((o.code, o.stdout.contains("reached the time limit")), (1, true), "{}", o.stdout);
    assert_eq!(w.read("fake/judged"), "");
}

#[test]
fn a_judge_that_takes_too_long_is_a_failure_of_the_attempt() {
    let w = World::new("slow-judge");
    w.steps("author", &["echo one >x.impl.wrt", "echo two >x.impl.wrt"]);
    w.steps("conform", &["echo '(conform'; exec sleep 30", OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&["--judge-timeout-s", "1"]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(w.read("out/runs/2/prompt.md").contains("more than 1 seconds"), "{}", o.stdout);
}

#[test]
fn a_judgment_without_a_valid_measurement_is_repeated_without_an_agent() {
    let busy = "echo '(conform :status inconclusive)'; exit 4";
    let w = World::new("busy");
    w.steps("author", &["echo one >x.impl.wrt"]);
    w.steps("conform", &[busy, busy, OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&["--judge-attempts", "3", "--judge-wait-s", "1"]);
    assert_eq!((o.code, o.stdout.contains("(result :status accepted :runs 2 ")), (0, true), "{}", o.stdout);
    assert_eq!((w.read("fake/judged").as_str(), o.stdout.matches("(judge :run 1 ").count()), ("one\none\none\n", 3));

    let w = World::new("always-busy");
    w.steps("author", &["echo one >x.impl.wrt"]);
    w.steps("conform", &[busy, busy]);
    let o = w.run(&["--judge-attempts", "2", "--judge-wait-s", "1"]);
    assert_eq!((o.code, o.stdout.contains("(result :status inconclusive :runs 1 ")), (4, true), "{}", o.stdout);
    assert!(!w.dir.join("out/accepted").exists());
}

#[test]
fn codex_does_not_start_unless_the_sandbox_holds() {
    for (name, probe) in [
        ("open", "echo 'can read the repository'; echo confined"),
        ("broken", "echo 'bwrap: failed'; exit 1"),
        ("silent", "true"),
        ("crashed", "echo confined; exit 9"),
    ] {
        let w = World::new(&format!("sandbox-{}", name));
        w.fake("probe", probe);
        let o = w.run(&[]);
        assert_eq!((o.code, o.stdout.contains("(result :status sandbox-failed")), (2, true), "{}", o.stdout);
        assert!(!w.read("fake/codex.args").contains("exec"), "{}: {}", name, w.read("fake/codex.args"));
    }
}

#[test]
fn the_probe_uses_the_bwrap_and_the_options_of_the_agent() {
    let w = World::new("bwrap");
    fs::create_dir(w.dir.join("allowed")).unwrap();
    let bwrap = w.dir.join("allowed/bwrap");
    script(&bwrap, &w.dir.join("fake"), "");
    w.steps("author", &["echo one >x.impl.wrt"]);
    w.steps("conform", &[OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&["--bwrap", bwrap.to_str().unwrap()]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let allowed = format!("{}:", w.dir.join("allowed").canonicalize().unwrap().display());
    assert!(w.read("fake/probe.path").starts_with(&allowed), "{}", w.read("fake/probe.path"));
    let args = w.read("fake/codex.args");
    let (probe, exec) = args.split_once('\n').unwrap();
    assert!(exec.starts_with("exec ") && exec.contains(&format!("PATH=\"{}", allowed)), "{}", exec);
    let limits = |s: &str| s[s.find("default_permissions").unwrap()..s.find("shell_environment_policy").unwrap()].to_string();
    assert_eq!(limits(probe), limits(exec));
    for want in ["--ignore-user-config", "--ephemeral", "web_search=\"disabled\"", "approval_policy=\"never\""] {
        assert!(exec.contains(want), "{}: {}", want, exec);
    }
    let reviewer = w.read("fake/claude.args");
    assert!(reviewer.contains("--restricted") && reviewer.contains("--tools  --permission-mode"), "{}", reviewer);
}

/// The home of the user, as Codex would find it without the loop.
fn user_home(w: &World) -> PathBuf {
    let home = w.dir.join("home");
    for dir in [".codex", ".agents/skills/s"] {
        fs::create_dir_all(home.join(dir)).unwrap();
    }
    fs::write(home.join(".codex/AGENTS.md"), "the instructions of the user\n").unwrap();
    fs::write(home.join(".agents/skills/s/SKILL.md"), "a skill of the user\n").unwrap();
    fs::write(home.join(".codex/auth.json"), "login 1\n").unwrap();
    home
}

#[test]
fn codex_gets_a_home_with_nothing_of_the_user_but_the_login() {
    let w = World::new("codex-home");
    let home = user_home(&w);
    // Codex refreshes the login while it writes.
    w.steps("author", &["echo one >x.impl.wrt; echo 'login 2' >\"$CODEX_HOME/auth.json\""]);
    w.steps("conform", &[OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&[]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let out = w.dir.join("out").canonicalize().unwrap();
    let homes = w.read("fake/codex.home");
    assert_eq!(homes.lines().count(), 2, "{}", homes);
    for line in homes.lines() {
        let [_, h, codex_home] = line.split(' ').collect::<Vec<_>>()[..] else { panic!("{}", line) };
        assert!(Path::new(h).starts_with(&out), "{}", line);
        assert_eq!(codex_home, format!("{}/.codex", h), "{}", line);
    }
    let files = w.read("fake/codex.home.files");
    assert_eq!(files, "sandbox ./.codex \nexec ./.codex ./.codex/auth.json \n", "only the login, and only for the run");
    assert_eq!(fs::read_to_string(home.join(".codex/auth.json")).unwrap(), "login 2\n", "a refreshed login goes back");
    let left = Command::new("find").arg(&out).args(["-name", "auth.json"]).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&left.stdout), "", "no login stays in the directory of the loop");
}

#[test]
fn a_login_the_user_changed_during_the_run_is_kept() {
    let w = World::new("codex-home-changed");
    let home = user_home(&w);
    w.steps(
        "author",
        &["echo one >x.impl.wrt; echo 'login 2' >\"$CODEX_HOME/auth.json\"; echo 'login 3' >\"$FAKE/../home/.codex/auth.json\""],
    );
    w.steps("conform", &[OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&[]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert_eq!(fs::read_to_string(home.join(".codex/auth.json")).unwrap(), "login 3\n");
}

#[test]
fn claude_can_write_and_codex_review_without_a_shell() {
    let mut w = World::new("claude");
    w.author = "claude";
    w.steps("author", &["echo one >x.impl.wrt"]);
    w.steps("conform", &[OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&[]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    let author = w.read("fake/claude.args");
    assert!(author.contains("--restricted") && author.contains("--tools Read,Edit,Write,Glob,Grep "), "{}", author);
    let reviewer = w.read("fake/codex.args");
    let (probe, exec) = reviewer.split_once('\n').unwrap();
    assert!(probe.starts_with("sandbox ") && exec.starts_with("exec "), "{}", reviewer);
    assert!(["shell_tool", "unified_exec", "view_image"].iter().all(|f| exec.contains(&format!("--disable {}", f))), "{}", exec);
    assert!(!reviewer.contains("\"write\""), "a reviewer writes nothing: {}", reviewer);
}

#[test]
fn what_the_author_cannot_fix_stops_the_loop() {
    // An error message may quote the program, but then its quotes are escaped.
    let spec_error = r#"echo '(error :kind spec :msg ":file \"x.impl.wrt\"" :file "x.spec.wrt")'; exit 2"#;
    for (name, author, conform, review, code, status) in [
        ("spec", "true", spec_error, "", 2, "spec-invalid"),
        ("panic", "true", "echo '(half'; exit 101", "", 101, "judge-failed"),
        // A crash is not a time limit, whatever its code.
        ("judge-killed", "true", "kill -KILL $$", "", 101, "judge-failed"),
        ("agent-killed", "kill -KILL $$", OK, "", 2, "agent-failed"),
        ("agent-124", "exit 124", OK, "", 2, "agent-failed"),
        ("nul-verdict", "true", OK, r"printf 'VERDICT: o\0k\n'", 2, "agent-failed"),
        ("agent", "exit 9", OK, "", 2, "agent-failed"),
        ("no-verdict", "true", OK, "echo 'VERDICT: ok'; echo 'or VERDICT: fix'", 2, "agent-failed"),
        ("reviewer", "true", OK, "echo 'VERDICT: ok'; exit 9", 2, "agent-failed"),
    ] {
        let w = World::new(&format!("stop-{}", name));
        w.steps("author", &[&format!("echo one >x.impl.wrt; {}", author)]);
        w.steps("conform", &[conform]);
        w.steps("review", &[review]);
        let o = w.run(&[]);
        assert_eq!((o.code, o.stdout.contains(&format!("(result :status {} ", status))), (code, true), "{}: {}", name, o.stdout);
        assert!(!w.dir.join("out/accepted").exists(), "{}", name);
    }
    let w = World::new("stop-check");
    w.fake("bad-spec", "");
    let o = w.run(&[]);
    assert_eq!((o.code, o.stdout.contains("(result :status spec-invalid ")), (2, true), "{}", o.stdout);
}

#[test]
fn the_judge_reads_the_spec_of_the_base_commit() {
    let w = World::new("base");
    fs::write(w.dir.join("repo/examples/x.spec.wrt"), "not approved\n").unwrap();
    w.steps("author", &["cat x.spec.wrt >x.impl.wrt"]);
    w.steps("conform", &[OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&[]);
    assert_eq!((o.code, w.read("fake/judged").as_str()), (0, "the spec\n"), "{}", o.stdout);
    assert_eq!(w.read("fake/judged-spec"), "the spec\n");
}

#[test]
fn links_choose_neither_the_spec_nor_the_guide() {
    let w = World::new("links");
    fs::create_dir(w.dir.join("repo/loose")).unwrap();
    fs::write(w.dir.join("repo/loose/x.spec.wrt"), "loose\n").unwrap();
    w.commit();
    let spec = w.dir.join("repo/examples/x.spec.wrt");
    fs::remove_file(&spec).unwrap();
    symlink("../loose/x.spec.wrt", &spec).unwrap();
    w.steps("author", &["echo one >x.impl.wrt"]);
    w.steps("conform", &[OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&[]);
    assert_eq!((o.code, w.read("fake/judged-spec").as_str()), (0, "the spec\n"), "{}", o.stdout);

    for file in ["docs/agent-guide.md", "examples/x.spec.wrt"] {
        let w = World::new("links-in-base");
        fs::write(w.dir.join("outside"), "outside\n").unwrap();
        fs::remove_file(w.dir.join("repo").join(file)).unwrap();
        symlink(w.dir.join("outside"), w.dir.join("repo").join(file)).unwrap();
        w.commit();
        let o = w.run(&[]);
        assert_eq!((o.code, o.stdout.as_str()), (2, ""), "{}", file);
    }
}

#[test]
fn the_reviewer_gets_the_bytes_that_were_judged() {
    let w = World::new("bytes");
    w.steps("author", &[r"printf 'a\0b' >x.impl.wrt", r"printf 'one\n\n\n' >x.impl.wrt"]);
    w.steps("conform", &[OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&[]);
    assert_eq!((o.code, o.stdout.contains(":files \"NUL byte: x.impl.wrt\"")), (0, true), "{}", o.stdout);
    assert_eq!(w.read("fake/judged"), "one\n\n\n");
    assert!(w.read("out/runs/3/prompt.md").contains("implementation\none\n\n\n"), "{}", w.read("out/runs/3/prompt.md"));
}

#[test]
fn an_attempt_whose_files_cannot_be_read_is_thrown_away() {
    let w = World::new("unreadable");
    w.steps(
        "author",
        &["echo bad >x.impl.wrt; echo x >.extra; chmod 111 .", "echo bad >x.impl.wrt; chmod 000 x.impl.wrt", "echo good >x.impl.wrt"],
    );
    w.steps("conform", &[OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&[]);
    assert_eq!((o.code, w.read("fake/judged").as_str()), (0, "good\n"), "{}", o.stdout);
}

#[test]
fn no_process_of_an_agent_or_a_judge_outlives_its_run() {
    let child = r#"bash -c 'trap "" TERM; echo $$ >>"$0/pids"; for i in {1..300}; do sleep 0.1; done' "$FAKE" & "#;
    let wait = r#"until [ -s "$FAKE/pids" ]; do sleep 0.01; done; "#;
    for (name, author, conform, args, code) in [
        ("exit", format!("{child}{wait} echo one >x.impl.wrt"), OK.to_string(), &[][..], 0),
        ("limit", format!("{child}{wait} exec sleep 30"), OK.to_string(), &["--timeout-s", "1"], 1),
        ("judge", "echo one >x.impl.wrt".to_string(), format!("{child}{wait} {OK}"), &[], 0),
    ] {
        let w = World::new(&format!("outlive-{}", name));
        w.steps("author", &[&author]);
        w.steps("conform", &[&conform]);
        w.steps("review", &["echo 'VERDICT: ok'"]);
        let o = w.run(args);
        assert_eq!(o.code, code, "{}: {}", name, o.stdout);
        let pids = w.read("fake/pids");
        assert!(!pids.is_empty(), "{}", name);
        assert_ended(&pids);
    }
}

fn assert_ended(pids: &str) {
    for pid in pids.lines() {
        // A zombie has ended, and only waits for its parent to notice.
        let stat = fs::read_to_string(format!("/proc/{}/stat", pid)).unwrap_or_default();
        assert!(stat.is_empty() || stat.contains(") Z "), "{}", stat);
    }
}

#[test]
fn stopping_the_loop_stops_its_agent() {
    let w = World::new("stopped");
    w.steps("author", &[r#"echo $$ >"$FAKE/pids"; exec sleep 30"#]);
    let mut running = w.command(&[]).stdout(Stdio::null()).stderr(Stdio::null()).spawn().unwrap();
    while w.read("fake/pids").is_empty() {
        assert!(running.try_wait().unwrap().is_none(), "the loop ended before its agent started");
        std::thread::yield_now();
    }
    assert!(Command::new("kill").args(["-TERM", &running.id().to_string()]).status().unwrap().success());
    assert_eq!(running.wait().unwrap().code(), Some(143));
    assert_ended(&w.read("fake/pids"));
}

#[test]
fn an_error_of_the_loop_is_not_a_rejection() {
    let w = World::new("error");
    w.steps("author", &["echo one >x.impl.wrt; rm -f ../../../judge/guide.md"]);
    let o = w.run(&[]);
    assert_eq!((o.code, o.stdout.contains("(result ")), (2, false), "{}", o.stdout);
}

#[test]
fn a_probe_that_hangs_is_stopped() {
    let w = World::new("probe-hangs");
    w.fake("probe", "sleep 30; echo confined");
    let o = w.run(&["--timeout-s", "1"]);
    assert_eq!((o.code, o.stdout.contains("(result :status sandbox-failed")), (2, true), "{}", o.stdout);
}

#[test]
fn the_agents_get_an_environment_of_their_own() {
    for author in ["codex", "claude"] {
        let mut w = World::new(&format!("environment-{}", author));
        w.author = author;
        w.steps("author", &["echo one >x.impl.wrt"]);
        w.steps("conform", &[OK]);
        w.steps("review", &["echo 'VERDICT: ok'"]);
        let o = w.run(&[]);
        assert_eq!(o.code, 0, "{}", o.stdout);
        let names = w.read("fake/agent.env");
        assert!(names.lines().any(|n| n == "HOME"), "{}", names);
        assert!(!names.lines().any(|n| ["CODEX_EXEC_SERVER_URL", "BASH_ENV", "CI"].contains(&n)), "{}", names);
    }
}

#[test]
fn output_that_is_not_s_expressions_is_recorded_as_a_string() {
    let w = World::new("output");
    w.steps("author", &["echo one >x.impl.wrt", "echo two >x.impl.wrt"]);
    w.steps("conform", &[r#"echo '(conform :counterexample (s "\"))'; exit 1"#, "echo '(conform :status ok :ms 0.5)'"]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&[]);
    assert_eq!(o.code, 0, "{}", o.stdout);
    assert!(o.stdout.contains(r#":exit 1 :output "(conform :counterexample (s \"\\\"))")"#), "{}", o.stdout);
    assert!(o.stdout.contains(":exit 0 :result ((conform :status ok :ms 0.5)"), "{}", o.stdout);
}

#[test]
fn bwrap_may_be_a_link_to_a_program_of_another_name() {
    let w = World::new("bwrap-link");
    fs::create_dir_all(w.dir.join("link")).unwrap();
    script(&w.dir.join("bin/bwrap-wrapper"), &w.dir.join("fake"), "");
    let bwrap = w.dir.join("link/bwrap");
    symlink("../bin/bwrap-wrapper", &bwrap).unwrap();
    w.fake("probe", "command -v bwrap >\"$FAKE/bwrap\"; echo confined");
    w.steps("author", &["echo one >x.impl.wrt"]);
    w.steps("conform", &[OK]);
    w.steps("review", &["echo 'VERDICT: ok'"]);
    let o = w.run(&["--bwrap", bwrap.to_str().unwrap()]);
    assert_eq!((o.code, w.read("fake/bwrap").trim()), (0, bwrap.to_str().unwrap()), "{}", o.stdout);
}

#[test]
fn bad_options_start_nothing() {
    let w = World::new("usage");
    let inside = w.dir.join("repo/out");
    for args in [
        &["--max-runs", "0"][..],
        &["--timeout-s", "x"],
        &["--author", "other"],
        &["--base", "nothing"],
        &["--bwrap", "/bin/sh"],
        &["--unknown"],
        &["--max-runs"],
        &["--out", inside.to_str().unwrap()],
        &["second.spec.wrt"],
    ] {
        let o = w.run(args);
        assert_eq!((o.code, o.stdout.as_str()), (2, ""), "{:?}", args);
    }
    assert!(!w.dir.join("out").exists() && !inside.exists());
}

#[test]
fn the_examples_in_the_guide_are_proved() {
    let guide = fs::read_to_string("docs/agent-guide.md").unwrap();
    let blocks: Vec<&str> = guide.split("```lisp\n").skip(1).map(|s| s.split("```").next().unwrap()).collect();
    assert!(!blocks.is_empty());
    if warrant::solver::Z3::find_for_test(2000).is_none() {
        return;
    }
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join("agent-guide.wrt");
    for block in blocks {
        fs::write(&path, block).unwrap();
        let o = Command::new(env!("CARGO_BIN_EXE_warrant")).arg("check").arg(&path).arg("--no-cache").output().unwrap();
        let out = String::from_utf8(o.stdout).unwrap();
        assert!(o.status.success() && out.contains(":failed 0 :unknown 0 :unsupported 0"), "{}", out);
        assert!(!out.contains(":termination assumed"), "{}", out);
    }
}

#[test]
fn the_guide_is_right_about_which_calls_nest() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let run = |name: &str, body: &str, contracts: &str| {
        let path = dir.join(format!("agent-guide-{}.wrt", name));
        let main = "(defn main [] -> i64 (:effects []) (len (f 250000)))";
        let f = "(defn f [n : i64] -> (Vec i64) (:effects []) (:ensures (>= (len result) 0))";
        fs::write(&path, format!("{} (if (= n 0) [] {}))\n{}\n", f, body, main)).unwrap();
        let o = Command::new(env!("CARGO_BIN_EXE_warrant")).arg("run").arg(&path).args(["--contracts", contracts]).output().unwrap();
        String::from_utf8(o.stdout).unwrap()
    };
    let cons = "(cons n (f (- n 1)))";
    assert_eq!(run("cons", cons, "off").trim(), "(result 250000)");
    for out in [run("checked", cons, "runtime"), run("concat", "(concat [n] (f (- n 1)))", "off"), run("tail", "(f (- n 1))", "off")] {
        assert!(out.contains(":kind stack"), "{}", &out[..out.len().min(200)]);
    }
}
