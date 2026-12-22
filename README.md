# BB(7) Non-Halting Proofs

Baseline: `7x2_holdouts_8882396.txt` (`8,882,396` machines).

| Files | Count | Status |
| :--- | ---: | :--- |
| `coq/` (`FAR7_Base.v`, `FAR7_000.v .. FAR7_113.v`) | `10,809` | Coq `8.20.1`, `109/109` `coqchk -norec`, `0` `Admitted` |
| `bb7_nonhalt_far_all_certs.jsonl.gz`, `bb7_nonhalt_far_all.txt` | `15,795` | Verified by `verify_all_far.cpp` (`10,809` Coq, `4,986` pending/warmup-only) |
| `bb7_embedded_bb6_nonhalt.txt` | `4,247` | BB(6) `_------` carry-over (separate from new BB(7) proofs) |
| `bb7_cpu_hits_audited.csv` | `1` | Cross-checked `HALT` (`bw=2,4,6`, `~7.268e31` steps; unverified hits marked explicitly) |

## Verify

```bash
sha256sum -c SHA256SUMS

g++ -O3 -pthread -std=c++17 verify_all_far.cpp -o verify_all_far
gzip -dc bb7_nonhalt_far_all_certs.jsonl.gz | ./verify_all_far /path/to/7x2_holdouts_8882396.txt --threads 8

# Copy coq/FAR7_*.v into ccz181078/busycoq (PR #126 BB72 + CTL.FAR) verify/
coqc $(cat _CoqProject) FAR7_Base.v
for f in FAR7_[0-9][0-9][0-9].v; do coqc $(cat _CoqProject) "$f" && coqchk -R . BusyCoq -Q ./BigInt BigInt -norec "BusyCoq.${f%.v}"; done
```
