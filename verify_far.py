#!/usr/bin/env python3
"""Standalone Python verifier for BB(7) NONHALT_FAR JSONL certificates.

Usage:
  gzip -dc bb7_nonhalt_far_8492_certs.jsonl.gz | python3 verify_far.py [--limit N]
"""
import argparse
import json
import sys


def verify_one(cert: dict) -> None:
    tm_str = cert["tm"]
    mirrored = bool(cert["mirrored"])
    warmup = int(cert["warmup"])
    dfa = cert["dfa"]
    delta = dfa["delta"]
    V = len(delta)
    v0 = int(dfa.get("v0", 0))
    assert v0 == 0, f"v0={v0}"
    assert delta[0][0] == 0, f"delta[0][0]={delta[0][0]}"
    assert all(0 <= a < V and 0 <= b < V for a, b in delta)

    parts = tm_str.split("_")
    assert len(parts) == 7
    trans = {}
    for qi, p in enumerate(parts):
        assert len(p) == 6
        for s in (0, 1):
            tr = p[s * 3:(s + 1) * 3]
            if tr == "---":
                trans[(qi, s)] = None
            else:
                w = int(tr[0])
                d = 1 if tr[1] == "R" else -1
                if mirrored:
                    d = -d
                nq = ord(tr[2]) - ord("A")
                assert 0 <= nq < 7
                trans[(qi, s)] = (w, d, nq)

    # 1. Simulate blank tape for `warmup` steps
    tape = {}
    head = 0
    q = 0
    for t in range(1, warmup + 1):
        s = tape.get(head, 0)
        tr = trans[(q, s)]
        assert tr is not None, f"halted during warmup at step {t}"
        w, d, nq = tr
        if w:
            tape[head] = 1
        elif head in tape:
            del tape[head]
        head += d
        q = nq

    lo = min(tape.keys()) if tape else head
    hi = max(tape.keys()) if tape else head
    left_bits = [tape.get(i, 0) for i in range(min(lo, head) - 1, head)]
    right_bits = [tape.get(i, 0) for i in range(max(hi, head) + 1, head, -1)]

    # 2. Exact unbounded Pre* NFA saturation on (Q x {0,1} x V) U {p_acc}
    N = 7 * 2 * V + 1
    p_acc = 7 * 2 * V
    def pid(qi, s, v):
        return (qi * 2 + s) * V + v

    adj0 = [0] * N
    adj1 = [0] * N
    acc = 1 << p_acc
    adj0[p_acc] |= 1 << p_acc
    adj1[p_acc] |= 1 << p_acc

    rrules = []
    for (qi, s), tr in trans.items():
        if tr is None:
            for v in range(V):
                p = pid(qi, s, v)
                acc |= 1 << p
                adj0[p] |= 1 << p_acc
                adj1[p] |= 1 << p_acc
        elif tr[1] == -1:
            w, _, nq = tr
            for v in range(V):
                p = pid(qi, s, v)
                vn = delta[v][w]
                adj0[p] |= 1 << pid(nq, 0, vn)
                adj1[p] |= 1 << pid(nq, 1, vn)
        else:
            rrules.append((qi, s, tr[0], tr[2]))

    pairs = [(vn, sn, delta[vn][sn]) for vn in range(V) for sn in (0, 1)]
    changed = True
    while changed:
        changed = False
        for qi, s, w, qn in rrules:
            for vn, sn, v in pairs:
                p = pid(qi, s, v)
                mid = pid(qn, sn, vn)
                mm = adj0[mid] if w == 0 else adj1[mid]
                or_acc = or0 = or1 = 0
                while mm:
                    lsb = mm & -mm
                    r = lsb.bit_length() - 1
                    if acc & lsb:
                        or_acc = 1
                    or0 |= adj0[r]
                    or1 |= adj1[r]
                    mm ^= lsb
                if or_acc and not (acc & (1 << p)):
                    acc |= 1 << p
                    changed = True
                if or0 & ~adj0[p]:
                    adj0[p] |= or0
                    changed = True
                if or1 & ~adj1[p]:
                    adj1[p] |= or1
                    changed = True

    # 3. Check reachability from (q, cur, delta(R)) reading L^rev then 0^*
    v_init = v0
    for b in right_bits:
        v_init = delta[v_init][b]
    cur = 1 << pid(q, tape.get(head, 0), v_init)
    for b in reversed(left_bits):
        nxt = 0
        mm = cur
        while mm:
            lsb = mm & -mm
            p = lsb.bit_length() - 1
            nxt |= adj0[p] if b == 0 else adj1[p]
            mm ^= lsb
        cur = nxt

    seen = frontier = cur
    while frontier:
        nf = 0
        mm = frontier
        while mm:
            lsb = mm & -mm
            p = lsb.bit_length() - 1
            nf |= adj0[p]
            mm ^= lsb
        frontier = nf & ~seen
        seen |= frontier

    assert not (seen & acc), f"FAIL: {tm_str} reaches halting state!"


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--stride", type=int, default=1)
    args = ap.parse_args()
    checked = 0
    for idx, line in enumerate(sys.stdin):
        line = line.strip()
        if not line:
            continue
        if idx % args.stride != 0:
            continue
        cert = json.loads(line)
        verify_one(cert)
        checked += 1
        if args.limit and checked >= args.limit:
            break
    print(f"PYTHON_VERIFY_FAR: {checked}/{checked} VERIFIED SOUND")


if __name__ == "__main__":
    main()
