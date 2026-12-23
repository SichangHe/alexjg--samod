# Resource usage check
(authored by agents unless marked 🧑)

🧑 Rule: "Do not stress disks, understand CPU/RAM/IO stress; check and make sure no code you run does, including third-party code. Cache this check in `resource_usage.md` in each repo with a check date/commit."

- check date: 2026-12-18; JS interop tests and ignored sweeps read in detail 2026-12-23
- commit checked: dfd61802f543bbfebebebc4aae71d4f05d3351f6 (branch vl-live; includes everything on vl-net-tests and vl-verus, so this file is on all three; some files below exist only on the newer branches)
- method: read the fork's diff against upstream `main` plus build entry points; nothing was run

## Findings
- no `build.rs` in this repo; heavy compile cost comes only from third-party crates via `cargo` (CPU/RAM bound, writes to `target/`)
- `samod/tests/netem.rs`, `samod/tests/net_stall.rs`: in-process tokio tests; two in-memory repos, short sleeps (≤ ~2 s each), small bounded loops; no file I/O, no subprocesses, no real network
  - its two `#[ignore]` tests run only on request: `sweep` does 480 runs by default, 20 at a time (`SWEEP_N`, `SWEEP_PAR`), up to a few seconds each; `bloom_false_positive_rate` does 14 million lookups on one core
- `samod/tests/js_interop` (needs features `tokio,tungstenite,axum`): once per test run, does `npm install` and `tsc` in `samod/interop-test-server`, then starts local `node` processes; the test server stores data in memory; disk cost is `node_modules`
- `verus/build.sh`: concatenates ~9 local `.rs` files into `samod_verified.rs` (one small write), then runs `verus/v.sh`
- `verus/v.sh`: one `verus` process on one file; CPU/RAM bound (SMT solver), no disk churn beyond its output
- `verus/explore.py N`: brute-force state search; CPU and RAM grow exponentially in `N`; keep `N` ≤ 3 (it is meant for tiny N); no file writes
- `verus/gencx.py`: fixed n = 2, prints to stdout; light
- `verus/asm17.py`, `verus/diff_orig.py`: read a few local files, write at most one; light
- `.github/workflows/*`: upstream CI; runs on GitHub, not locally

## Verdict
- safe to run locally with ordinary care; no code here stresses disks
- not checked: actual run times and RAM peaks (nothing was run), and the source of third-party npm and cargo packages
- watch: `--all-features` tests (they trigger `npm install`), parallel `cargo` builds (cap with `-j`) and large `explore.py` N
