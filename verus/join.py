#!/usr/bin/env python3
"""Make the crate that joins the two proofs.

usage: python3 -I join.py AUTOMERGE_VERUS_DIR OUT_DIR
AUTOMERGE_VERUS_DIR: folder verus/ of the Automerge fork (branch vl-join). Then run: verus --crate-type lib OUT_DIR/lib.rs

OUT_DIR gets the files of the Automerge proof, `samod.rs` (model_base.rs and the parts of this folder as one module) and code.rs.
The definitions in SHARED stand in both proofs. This script checks that they are the same text and keeps one copy, the one of the
Automerge proof. So the two proofs speak about the same things.
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PARTS = ["model_base.rs", "part11.rs", "part11b.rs", "part13.rs", "part14.rs", "part15.rs", "part16.rs", "part17.rs", "part18.rs", "part19.rs"]
SHARED = ["struct Have", "struct Msg", "struct Peer", "type Deps"] + ["open spec fn " + f for f in (
    "wf closed bounded heads reach closure walk missing opt_set must_reset all_last_sync hashes_to_send send_set report_in_sync drain_ok recv tmo").split()]

def item(src, head):
    """Text of `pub HEAD...`, up to the matching brace or the semicolon."""
    ms = list(re.finditer(r"^pub " + re.escape(head) + r"\b", src, re.M))
    if len(ms) != 1: sys.exit(f"{head}: found {len(ms)} times")
    i = ms[0].start(); j = i; depth = 0
    while True:
        c = src[j]
        if c == "{": depth += 1
        if c == "}":
            depth -= 1
            if depth == 0: return i, j + 1
        if c == ";" and depth == 0: return i, j + 1
        j += 1

def main():
    am, out = sys.argv[1:]
    model = open(os.path.join(am, "model.rs")).read()
    samod = "".join(open(os.path.join(HERE, p)).read() for p in PARTS)
    for h in SHARED:
        a, b = item(model, h), item(samod, h)
        if model[a[0]:a[1]] != samod[b[0]:b[1]]: sys.exit(f"{h}: the two proofs define it differently")
        samod = samod[:b[0]] + samod[b[1]:]
    samod = samod.replace("fn main() {}", "", 1)
    samod = re.sub(r"^(?=(broadcast )?proof fn )", "pub ", samod, flags=re.M)
    names = ", ".join(h.split()[-1] for h in SHARED)
    samod = samod.replace("use vstd::prelude::*;\n", "use vstd::prelude::*;\npub use crate::model::{" + names + "};\n", 1)
    os.makedirs(out, exist_ok=True)
    for f in os.listdir(am):
        if f.endswith(".rs"): open(os.path.join(out, f), "w").write(open(os.path.join(am, f)).read())
    open(os.path.join(out, "samod.rs"), "w").write(samod)
    open(os.path.join(out, "code.rs"), "w").write(open(os.path.join(HERE, "code.rs")).read())
    open(os.path.join(out, "lib.rs"), "a").write("pub mod samod;\npub mod code;\n")
    print(f"{len(SHARED)} shared definitions are the same text in both proofs")
main()
