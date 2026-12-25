# BB(7) Non-Halting Proofs

Baseline: `mhyuga` (`visvirial/busy-beaver-7`) `2026-12-22` open holdouts — **`8,870,546`** in the 12.66M list (`7x2_holdouts_8882396.txt \ halt_main.txt`; `0` overlap with `halt_main`, `halt_accel`, or `nonhalt_cyclers_tc_accel`) plus **`8,176`** open offshoot/children (`6,769` `halt_accel` children + `1,024` `gpulin34` children + `383` `520`-offshoot; **`8,878,722`** total).

| Files | Count | Status |
| :--- | ---: | :--- |
| `coq/` (`FAR7_Base.v`, `FAR7_000.v .. FAR7_191.v`, `RRBA7_Base.v`, `RRBA7_000.v .. RRBA7_478.v`, `BlockSim72.v`, `BSIM7_000.v .. BSIM7_023.v`) | `20,924` | Formal Coq `8.20.1` (`187/187` `coqchk -norec`, `363/363` `RRBA7/BSIM7` `coqc` `vm_cast_no_check`, `0` `Admitted`) |
| `bb7_children_offshoot_nonhalt.txt`, `coq/Extra_*.v` (`CTL7_Base.v`) | `457` | Formal Coq `8.20.1` (`6/6` `coqchk -norec`, `0` `Admitted`; `380` `halt_accel` + `69` `gpulin34` children + `8` offshoot) |
| `bb7_nonhalt_far_all_certs.jsonl.gz`, `bb7_nonhalt_far_all.txt` | `23,557` | `verify_all_far.cpp` (`20,924` Coq-proven, `1,024` `W=0`/new queued, `1,609` `W>0` verifier-only / not in Coq) |
| `bb7_embedded_bb6_nonhalt.txt` | `4,247` | BB(6) `_------` carry-over (all `4,247` open in `8,870,546`; separate from new BB(7) proofs) |
| `bb7_cpu_hits_audited.csv` | `1` | Macro/floating-point cross-check only (`bw=2,4,6`, `~7.268e31` steps, not in `halt_accel`; NOT a formal Coq proof) |

## Verification Notes

- **Kernel verification:** `FAR7` shards (`native_cast_no_check`) and `Extra_*.v` are kernel-verified by `coqchk -norec`; `RRBA7` and axiom-free `BSIM7` shards (`vm_cast_no_check`) are kernel-verified directly by `coqc` at `Qed` (matching `visvirial/busy-beaver-7`, `0` `Admitted`). `./verify_coq.sh` runs both checks automatically against pinned `ccz181078/busycoq` `2e097796` + PR `#126` `5f6d8296`.
- **Scope:** Only `coq/` (`20,924` main [FAR7=17,558, FAR7B2=0, RRBA7=3,303, BSIM7=63, CTL7D=0] + `457` children/offshoot = **`21,381`** total, reducing `8,878,722` open machines to **`8,857,341`**) is formally machine-checked in Coq. Warmup certificates (`W>0`) are checked only by standalone C++17 `verify_all_far.cpp` and are **not** formal Coq proofs.

## Verify

```bash
sha256sum -c SHA256SUMS

# 1-command Coq 8.20.1 + coqchk -norec verification (clones pinned busycoq + PR #126)
./verify_coq.sh --sample   # fast check: FAR7_000.v + FAR7_079.v (200 lemmas)
./verify_coq.sh            # full check: all coq/*.v shards (main + Extra_*)

# Independent C++17 certificate verification (all W=0 and W>0 main certs)
g++ -O3 -pthread -std=c++17 verify_all_far.cpp -o verify_all_far
gzip -dc bb7_nonhalt_far_all_certs.jsonl.gz | ./verify_all_far /path/to/7x2_holdouts_8882396.txt --threads 8
```
