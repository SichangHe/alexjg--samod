#!/usr/bin/env python3
"""Print how the functions copied into code.rs differ from the originals (comments, `proof` blocks and ghost lines left out).

usage: python3 -I diff_orig.py [--update]
The result must equal expected_diff.txt (exit 1 if not); --update rewrites that file. The Automerge fork is expected next to this one.
"""
import difflib, os, re, sys
here = os.path.dirname(os.path.abspath(__file__))
ver = open(os.path.join(here, "code.rs")).read()
SAMOD = os.path.join(here, "../samod-core/src/actors/document/peer_doc_connection.rs")
STATE = os.path.join(here, "../../automerge--automerge/rust/automerge/src/sync/state.rs")
def body(src, name, start=0):
    m = re.compile(r"fn " + name + r"\b").search(src, start)
    # the body starts at the first `{` that ends a line, or stands alone on it
    i = re.compile(r"\{[ \t]*\n").search(src, m.end()).start(); j = i; depth = 0
    while True:
        depth += (src[j] == "{") - (src[j] == "}"); j += 1
        if depth == 0: return src[i + 1:j - 1]
def strip(b):
    out = ""; i = 0
    while True:
        j = b.find("proof {", i)
        if j < 0: b = out + b[i:]; break
        out += b[i:j]; k = j + 7; depth = 1
        while depth: depth += (b[k] == "{") - (b[k] == "}"); k += 1
        i = k
    b = re.sub(r"\n\s*invariant .*?\n(?=\s*\{)", "\n", b, flags=re.S)
    return re.sub(r"\n\s*(let ghost|assert\().*", "", b)
def norm(b): return [l for l in (re.sub(r"\s+", " ", x).strip() for x in b.splitlines()) if l and not l.startswith("//")]
out = []
def cmp(path, orig_anchor, ver_anchor, fns):
    o = open(path).read()
    for f in fns:
        a = norm(body(o, f, o.index(orig_anchor))); b = norm(strip(body(ver, f, ver.index(ver_anchor))))
        out.append("=== " + f + (" (identical)" if a == b else ""))
        out.extend(difflib.unified_diff(a, b, "original", "code.rs", lineterm="", n=0))
cmp(STATE, "impl State {", "impl State {", ["new", "new_read_only", "set_read_only"])
cmp(SAMOD, "impl PeerDocConnection {", "impl PDC {", ["reset_sync_state", "prepare_request", "on_sync_timeout", "receive_sync_message", "generate_sync_messages"])
text = "\n".join(out) + "\n"; exp = os.path.join(here, "expected_diff.txt")
if "--update" in sys.argv: open(exp, "w").write(text)
print(text, end="")
sys.exit(0 if open(exp).read() == text else 1)
