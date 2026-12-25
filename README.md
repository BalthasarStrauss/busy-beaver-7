# BB(7) Coq Proofs

Baseline: `mhyuga` (`visvirial/busy-beaver-7`, `2026-12-22`) — `8,870,546` main + `8,176` children/offshoot = `8,878,722` open machines (`0` overlap with `halt_main`, `halt_accel`, or `nonhalt_cyclers_tc_accel`).

| Files | Count | Status |
| :--- | ---: | :--- |
| `coq/` (`FAR7_000.v .. FAR7_191.v`, `RRBA7_000.v .. RRBA7_478.v`, `BSIM7_000.v .. BSIM7_122.v`) | `21,158` | Coq `8.20.1`, `0` `Admitted` (`FAR7`: `17,558` (`187` `coqchk -norec`); `RRBA7`: `3,303` (`342` `vm_cast_no_check`); `BSIM7`: `297` (`100` axiom-free `vm_cast_no_check`)) |
| `coq/Extra_*.v`, `bb7_children_offshoot_nonhalt.txt` | `457` | Coq `8.20.1`: `6/6` `coqchk -norec`, `0` `Admitted` (`380` `halt_accel` + `69` `gpulin34` children + `8` offshoot) |

Total: **`21,615`** formally verified Coq proofs (`8,878,722` → **`8,857,107`** open). Lists: `bb7_coq_proven.txt` (main) and `bb7_children_offshoot_nonhalt.txt` (children/offshoot).

Only formal Coq `8.20.1` proofs (`0` `Admitted`) are published here (`ccz181078/busycoq` `2e097796` + PR `#126` `5f6d8296`).

## Verify

```bash
sha256sum -c SHA256SUMS
./verify_coq.sh --sample   # fast smoke check (FAR7_000.v + FAR7_079.v)
./verify_coq.sh            # full check: all coq/*.v shards
```
