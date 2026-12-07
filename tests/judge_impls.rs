//! Drives `scripts/judge-impls`, the required `judge` check, in a repository
//! of its own with a `warrant` that exits with the code an implementation
//! file holds.
#![expect(clippy::disallowed_methods, reason = "these tests start the judge script and git")]

use std::fs;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::Command;

struct Repo {
    dir: PathBuf,
}

struct Out {
    code: i32,
    stdout: String,
}

impl Repo {
    fn new(name: &str) -> Repo {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("judge-impls").join(name);
        if dir.exists() {
            fs::remove_dir_all(&dir).unwrap();
        }
        for sub in ["repo/scripts", "repo/examples", "fake"] {
            fs::create_dir_all(dir.join(sub)).unwrap();
        }
        fs::copy("scripts/judge-impls", dir.join("repo/scripts/judge-impls")).unwrap();
        // The judge runs it with only PATH, so it finds its files by a path in its text.
        let warrant = format!(
            "#!/usr/bin/env bash\nFAKE='{}'\necho \"$@\" >>\"$FAKE/args\"\nenv | cut -d= -f1 >>\"$FAKE/env\"\necho '(conform :status x)'\nexit \"$(cat \"$3\")\"\n",
            dir.join("fake").display()
        );
        fs::write(dir.join("fake/warrant"), warrant).unwrap();
        fs::set_permissions(dir.join("fake/warrant"), fs::Permissions::from_mode(0o755)).unwrap();
        let r = Repo { dir };
        r.git(&["init", "-q", "-b", "main"]);
        r
    }

    fn git(&self, args: &[&str]) {
        let identity = ["-c", "user.name=test", "-c", "user.email=test@localhost", "-c", "commit.gpgsign=false"];
        let done = Command::new("git").current_dir(self.dir.join("repo")).args(identity).args(args).status();
        assert!(done.unwrap().success(), "git {:?}", args);
    }

    fn write(&self, path: &str, text: &str) {
        fs::write(self.dir.join("repo").join(path), text).unwrap();
    }

    /// Commits the tree; the first commit is the base the judge compares with.
    fn commit(&self) {
        self.git(&["add", "-A"]);
        self.git(&["commit", "-q", "--no-verify", "--allow-empty", "-m", "c"]);
    }

    fn judge(&self) -> Out {
        let base = Command::new("git").current_dir(self.dir.join("repo")).args(["rev-list", "--max-parents=0", "HEAD"]).output().unwrap();
        let base = String::from_utf8(base.stdout).unwrap();
        let out = Command::new("bash")
            .current_dir(self.dir.join("repo"))
            .arg("scripts/judge-impls")
            .args(["--base", base.trim(), "--warrant"])
            .arg(self.dir.join("fake/warrant"))
            .env("GITHUB_TOKEN", "secret")
            .output()
            .unwrap();
        Out { code: out.status.code().unwrap(), stdout: String::from_utf8(out.stdout).unwrap() }
    }

    fn calls(&self) -> String {
        fs::read_to_string(self.dir.join("fake/args")).unwrap_or_default()
    }
}

#[test]
fn an_implementation_that_conforms_passes() {
    let r = Repo::new("ok");
    r.write("examples/a.spec.wrt", "spec");
    r.write("examples/a.impl.wrt", "0");
    r.commit();
    let out = r.judge();
    assert_eq!(out.code, 0, "{}", out.stdout);
    assert!(out.stdout.contains("(judge :impl \"examples/a.impl.wrt\" :code 0)"), "{}", out.stdout);
    // No --cache-dir: an agent can write to any cache the judge would read (D39).
    assert_eq!(r.calls(), "conform examples/a.spec.wrt examples/a.impl.wrt --attempts 10 --wait-s 30\n");
}

#[test]
fn any_exit_code_but_0_fails_including_no_valid_timing() {
    for code in ["1", "2", "3", "4", "101"] {
        let r = Repo::new(&format!("code-{}", code));
        r.write("examples/a.spec.wrt", "spec");
        r.write("examples/a.impl.wrt", "0");
        r.write("examples/b.spec.wrt", "spec");
        r.write("examples/b.impl.wrt", code);
        r.commit();
        let out = r.judge();
        assert_eq!(out.code, 1, "conform exit {}: {}", code, out.stdout);
        assert!(out.stdout.contains(&format!(":code {})", code)), "{}", out.stdout);
    }
}

#[test]
fn an_implementation_without_a_spec_fails_without_a_judgment() {
    let r = Repo::new("no-spec");
    r.write("examples/a.impl.wrt", "0");
    r.commit();
    let out = r.judge();
    assert_eq!(out.code, 1, "{}", out.stdout);
    assert!(out.stdout.contains(":reason \"no spec examples/a.spec.wrt\""), "{}", out.stdout);
    assert_eq!(r.calls(), "");
}

#[test]
fn a_link_is_not_judged() {
    let r = Repo::new("link");
    r.write("examples/a.spec.wrt", "spec");
    r.write("examples/other.wrt", "0");
    symlink("other.wrt", r.dir.join("repo/examples/a.impl.wrt")).unwrap();
    r.commit();
    let out = r.judge();
    assert_eq!(out.code, 1, "{}", out.stdout);
    assert!(out.stdout.contains(":reason \"not a regular file\""), "{}", out.stdout);
    assert_eq!(r.calls(), "");
}

#[test]
fn deleting_or_renaming_an_implementation_of_the_base_fails() {
    for (name, change) in
        [("delete", &["rm", "-q", "examples/a.impl.wrt"][..]), ("rename", &["mv", "examples/a.impl.wrt", "examples/c.impl.wrt"][..])]
    {
        let r = Repo::new(name);
        r.write("examples/a.spec.wrt", "spec");
        r.write("examples/a.impl.wrt", "0");
        r.write("examples/c.spec.wrt", "spec");
        r.commit();
        r.git(change);
        r.commit();
        let out = r.judge();
        assert_eq!(out.code, 1, "{}: {}", name, out.stdout);
        assert!(out.stdout.contains("(judge :impl \"examples/a.impl.wrt\" :status failed :reason \"deleted\")"), "{}", out.stdout);
    }
}

#[test]
fn a_spec_waiting_for_an_implementation_passes() {
    let r = Repo::new("spec-only");
    r.write("examples/a.spec.wrt", "spec");
    r.commit();
    let out = r.judge();
    assert_eq!(out.code, 0, "{}", out.stdout);
    assert_eq!(r.calls(), "");
}

#[test]
fn the_judgment_gets_only_path_from_the_environment() {
    let r = Repo::new("env");
    r.write("examples/a.spec.wrt", "spec");
    r.write("examples/a.impl.wrt", "0");
    r.commit();
    assert_eq!(r.judge().code, 0);
    let env = fs::read_to_string(r.dir.join("fake/env")).unwrap();
    let mut names: Vec<&str> = env.lines().collect();
    names.sort();
    // bash itself sets PWD, SHLVL and _.
    assert_eq!(names, ["PATH", "PWD", "SHLVL", "_"]);
}

#[test]
fn a_wrong_option_is_a_usage_error() {
    let r = Repo::new("usage");
    r.commit();
    let out = Command::new("bash").current_dir(r.dir.join("repo")).args(["scripts/judge-impls", "--nope"]).output().unwrap();
    assert_eq!(out.status.code(), Some(2));
}
