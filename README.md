# BB(7) Coq Proofs

Baseline: `mhyuga` (`visvirial/busy-beaver-7`, `2026-12-22`; `0` overlap with `halt_main`, `halt_accel`, or `nonhalt_cyclers_tc_accel`).

| Files | Count | Status |
| :--- | ---: | :--- |
| `coq/` (`FAR7_000.v .. FAR7_194.v`, `RRBA7_000.v .. RRBA7_964.v`, `BSIM7_000.v .. BSIM7_997.v`, `CTL7D_000.v .. CTL7D_000.v`) | `28,816` | Coq `8.20.1`, `0` `Admitted` (`FAR7`: `17,603` (`190` `coqchk -norec`); `RRBA7`: `8,419` (`759` `vm_cast_no_check`); `BSIM7`: `2,789` (`2,752` halt, `37` non-halt; `981` axiom-free `vm_cast_no_check`); `CTL7D`: `5` (`1` `coqchk -norec`)) |
| `coq/Extra_*.v`, `bb7_children_offshoot_nonhalt.txt` | `457` | Coq `8.20.1`: `6/6` `coqchk -norec`, `0` `Admitted` (`380` `halt_accel` + `69` `gpulin34` children + `8` offshoot) |

Total: **`29,273`** formally verified Coq proofs. Lists: `bb7_coq_nonhalt.txt` (`26,064`), `bb7_coq_halt.txt` (`2,752`), and `bb7_children_offshoot_nonhalt.txt` (`457`).

Only formal Coq `8.20.1` proofs (`0` `Admitted`) are published here (`ccz181078/busycoq` `2e097796` + PR `#126` `5f6d8296`).

## Verify

```bash
sha256sum -c SHA256SUMS
./verify_coq.sh --sample   # fast smoke check (FAR7_000.v + FAR7_079.v)
./verify_coq.sh            # full check: all coq/*.v shards
```
