# BB(7) Non-Halting Proofs

Baseline: `7x2_holdouts_8882396.txt` (`8,882,396` undecided machines after `visvirial/busy-beaver-7` `9,094,862` minus `>10^10`-step block-sim halters; `visvirial` `af909393` covers children of halters outside this list).

| Files | Count | Status |
| :--- | ---: | :--- |
| `coq/` (`FAR7_Base.v`, `FAR7_000.v .. FAR7_114.v`) | `10,909` | Formal Coq `8.20.1` (`110/110` `coqchk -norec`, `0` `Admitted`) |
| `bb7_nonhalt_far_all_certs.jsonl.gz`, `bb7_nonhalt_far_all.txt` | `16,330` | `verify_all_far.cpp` (`10,909` Coq-proven, `3,837` `W=0` queued, `1,584` `W>0` verifier-only / not in Coq) |
| `bb7_embedded_bb6_nonhalt.txt` | `4,247` | BB(6) `_------` carry-over (separate from new BB(7) proofs) |
| `bb7_cpu_hits_audited.csv` | `1` | Macro/floating-point cross-check only (`bw=2,4,6`, `~7.268e31` steps; NOT a formal Coq proof; unverified hits marked) |

## Verification Notes

- **Kernel verification:** `coq/FAR7_*.v` use `native_cast_no_check` (unchecked by `coqc`); actual kernel verification is performed by `coqchk -norec`, which `./verify_coq.sh` runs automatically on every shard (against pinned `ccz181078/busycoq` `2e097796` + PR `#126` `5f6d8296`).
- **Scope:** Only `coq/` (`bb7_nonhalt_coq_w0.txt`) is formally machine-checked in Coq (`W=0` `CTL.FAR`). Warmup certificates (`W>0`, `bb7_nonhalt_warmup_only.txt`) are checked only by the standalone C++17 `verify_all_far.cpp` and are **not** formal Coq proofs.

## Verify

```bash
sha256sum -c SHA256SUMS

# 1-command Coq 8.20.1 + coqchk -norec verification (clones pinned busycoq + PR #126)
./verify_coq.sh --sample   # fast check: FAR7_000.v + FAR7_079.v (200 lemmas)
./verify_coq.sh            # full check: all coq/*.v shards

# Independent C++17 certificate verification (all W=0 and W>0 certs)
g++ -O3 -pthread -std=c++17 verify_all_far.cpp -o verify_all_far
gzip -dc bb7_nonhalt_far_all_certs.jsonl.gz | ./verify_all_far /path/to/7x2_holdouts_8882396.txt --threads 8
```
