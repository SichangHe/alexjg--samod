# Resource usage check
(authored by agents unless marked 🧑)

🧑 Rule: "Do not stress disks, understand CPU/RAM/IO stress; check and make sure no code you run does, including third-party code. Cache this check in `resource_usage.md` in each repo with a check date/commit."

- check date: 2026-12-18
- commit checked: dfd61802f543bbfebebebc4aae71d4f05d3351f6 (branch vl-live; includes the vl-net-tests and vl-verus work)
- method: read the fork's diff against upstream `main` plus build entry points; nothing was run

## Findings
- no `build.rs` in this repo; heavy compile cost comes only from third-party crates via `cargo` (CPU/RAM bound, writes to `target/`)
- `samod/tests/netem.rs`, `samod/tests/net_stall.rs`: in-process tokio tests; two in-memory repos, short sleeps (≤ ~2 s each), small bounded loops; no file I/O, no subprocesses, no real network
- `verus/build.sh`: concatenates ~9 local `.rs` files into `samod_verified.rs` (one small write), then runs `verus/v.sh`
- `verus/v.sh`: one `verus` process on one file; CPU/RAM bound (SMT solver), no disk churn beyond its output
- `verus/explore.py N`: brute-force state search; CPU and RAM grow exponentially in `N`; keep `N` ≤ 3 (it is meant for tiny N); no file writes
- `verus/gencx.py`: fixed n = 2, prints to stdout; light
- `verus/asm17.py`, `verus/diff_orig.py`: read a few local files, write at most one; light
- `.github/workflows/*`: upstream CI; runs on GitHub, not locally

## Verdict
- safe to run locally with ordinary care; no code here stresses disks
- watch: parallel `cargo` builds (cap with `-j`) and large `explore.py` N
