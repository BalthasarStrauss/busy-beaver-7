# BB(7) Coq Proofs

Baseline: `7x2_open_8870546.txt` (`mhyuga`, `visvirial/busy-beaver-7`, `2026-12-22`; `0` overlap with `halt_main`, `halt_accel`, `nonhalt_cyclers_tc_accel`, or `#bb7` Dec 24–26 submissions).

| Files | Count | Status |
| :--- | ---: | :--- |
| `coq/` (`FAR7_000.v .. FAR7_195.v`, `RRBA7_000.v .. RRBA7_3405.v`, `BSIM7_000.v .. BSIM7_11492.v`, `CTL7D_000.v .. CTL7D_6121.v`, `IND7_000.v .. IND7_151.v`, `BEC7_000.v .. BEC7_2159.v`) | `252,113` | Coq `8.20.1`, `0` `Admitted` (`FAR7`: `17,614` (`191` `coqchk -norec`); `RRBA7`: `15,072` (`2438` `vm_cast_no_check`); `BSIM7`: `13,124` (`12,991` halt, `133` non-halt; `11347` axiom-free `vm_cast_no_check`); `CTL7D`: `150,224` (`6122` `vm_cast_no_check`); `IND7`: `3,728` (`152` axiom-free `vm_cast_no_check`); `BEC7`: `52,353` (`2160` axiom-free `vm_cast_no_check`); 2 proven by >1 family) |
| `coq/Extra_*.v`, `bb7_children_offshoot_nonhalt.txt` | `90` | Coq `8.20.1`: `5/5` `coqchk -norec`, `0` `Admitted` (`57` `halt_accel` + `25` `gpulin34` children + `8` offshoot) |

Total: **`252,203`** formally verified Coq proofs. Lists: `bb7_coq_nonhalt.txt` (`239,122`), `bb7_coq_halt.txt` (`12,991`), and `bb7_children_offshoot_nonhalt.txt` (`90`).

Only formal Coq `8.20.1` proofs (`0` `Admitted`) are published here (`ccz181078/busycoq` `2e097796` + PR `#126` `5f6d8296`).

## Proof Families

| Prefix | Method / Coq Base | Axioms |
| :--- | :--- | :--- |
| `FAR7` | Explicit-DFA Finite Automata Reduction (`FAR7_Base.v`, `coqchk -norec`) | `PrimInt63` / `PArray` (`busycoq`) |
| `CTL7D` | `busycoq` `CTL72` (`RWL_mod`, `CPS_LRU`, `RNGS_mod_QSym`, orig/mir; `CTL7_Decider_Base.v`) | `PrimInt63` / `PArray` (`busycoq`) |
| `RRBA7` | `busycoq` `RRBA` (`RRBA7_Base.v`, orig/mir) | `PrimInt63` / `PArray` (`busycoq`) |
| `BSIM7` | Accelerated block simulator for halters & cyclers (`BlockSim72.v`) | `0` (`Closed under the global context`) |
| `IND7` | `busycoq` `Inductive` non-halting prover (`IND7_Base.v`) | `0` (`Closed under the global context`) |
| `BEC7` | Binary-counter induction (`BEC` / `BEC_Pos`, orig/mir; `BEC7_Base.v` over `Inductive`) | `0` (`Closed under the global context`) |

## Verify

```bash
git clone --depth 1 https://github.com/BalthasarStrauss/busy-beaver-7.git
cd busy-beaver-7
sha256sum -c SHA256SUMS
./verify_coq.sh --sample   # fast smoke check (1 shard per family)
./verify_coq.sh            # full check: all coq/*.v shards
```
