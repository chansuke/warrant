//! Drives `scripts/check-scope`, the required `scope` check, with file lists
//! in the form the workflow passes it.
#![expect(clippy::disallowed_methods, reason = "these tests start the scope script")]

use std::io::Write;
use std::process::{Command, Stdio};

struct Out {
    code: i32,
    stdout: String,
}

fn scope(changed: &str, files: &str) -> Out {
    let mut child = Command::new("bash")
        .args(["scripts/check-scope", "--changed", changed])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(files.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    Out { code: out.status.code().unwrap(), stdout: String::from_utf8(out.stdout).unwrap() }
}

#[test]
fn implementations_alone_pass() {
    let out = scope("2", "modified\texamples/msort.impl.wrt\t\nadded\texamples/sum.impl.wrt\t\n");
    assert_eq!(out.code, 0, "{}", out.stdout);
    assert_eq!(out.stdout, "(scope :status ok :files 2)\n");
}

#[test]
fn any_other_file_fails() {
    for path in [
        "examples/msort.spec.wrt",
        "src/conform.rs",
        ".github/workflows/ci.yml",
        ".github/CODEOWNERS",
        "scripts/judge-impls",
        "examples/sub/x.impl.wrt",
        "x.impl.wrt",
        "examples/msort.impl.wrt.bak",
        "examples/a\\tb.impl.wrt",
    ] {
        let out = scope("2", &format!("modified\texamples/msort.impl.wrt\t\nmodified\t{}\t\n", path));
        assert_eq!(out.code, 1, "{}: {}", path, out.stdout);
        assert!(out.stdout.contains(":status failed :file"), "{}", out.stdout);
    }
}

#[test]
fn a_rename_is_judged_by_both_names() {
    let into = scope("1", "renamed\texamples/msort.impl.wrt\texamples/msort.spec.wrt\n");
    assert_eq!(into.code, 1, "{}", into.stdout);
    assert!(into.stdout.contains(":file \"examples/msort.spec.wrt\" :change renamed"), "{}", into.stdout);
    let out_of = scope("1", "renamed\tsrc/x.rs\texamples/msort.impl.wrt\n");
    assert_eq!(out_of.code, 1, "{}", out_of.stdout);
    assert_eq!(scope("1", "renamed\texamples/b.impl.wrt\texamples/a.impl.wrt\n").code, 0);
}

#[test]
fn a_list_shorter_than_the_pull_request_fails() {
    let out = scope("3001", "modified\texamples/msort.impl.wrt\t\n");
    assert_eq!(out.code, 1, "{}", out.stdout);
    assert!(out.stdout.contains("listed 1 of 3001 files"), "{}", out.stdout);
}

#[test]
fn a_missing_count_is_a_usage_error() {
    assert_eq!(scope("", "").code, 2);
    assert_eq!(scope("x", "").code, 2);
}
