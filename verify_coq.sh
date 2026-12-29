#!/usr/bin/env bash
# Reproducible one-command Coq 8.20.1 + coqchk -norec verification for BB(7) proofs.
# Usage:
#   ./verify_coq.sh              # Full check of all coq/*.v shards
#   ./verify_coq.sh --sample     # Fast smoke check (1 shard per family)
#   ./verify_coq.sh --jobs 8 --workdir .busycoq_build
set -euo pipefail

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BUSYCOQ_URL="https://github.com/ccz181078/busycoq.git"
BUSYCOQ_COMMIT="2e0977966d89c5434b93f982351697a19179f8bb"
PR126_COMMIT="5f6d82967417098d2020c8e5cc1f6f33a53a9add"

JOBS=8
WORKDIR="$REPO_DIR/.busycoq_build"
SAMPLE=0

while [[ $# -gt 0 ]]; do
    case "$1" in
        --jobs) JOBS="$2"; shift 2 ;;
        --workdir) WORKDIR="$2"; shift 2 ;;
        --sample) SAMPLE=1; shift ;;
        -h|--help)
            echo "Usage: $0 [--sample] [--jobs N] [--workdir DIR]"
            exit 0 ;;
        *) echo "Unknown option: $1" >&2; exit 1 ;;
    esac
done

command -v coqc >/dev/null 2>&1 || { echo "ERROR: coqc not found in PATH (requires Coq 8.20.x)." >&2; exit 1; }
command -v coqchk >/dev/null 2>&1 || { echo "ERROR: coqchk not found in PATH." >&2; exit 1; }
command -v git >/dev/null 2>&1 || { echo "ERROR: git not found in PATH." >&2; exit 1; }

echo "[verify_coq] $(coqc --version | head -n 1)"

# 1. Check 0 Admitted across all proof files
admitted_cnt=$(find "$REPO_DIR/coq" -maxdepth 1 -name '*.v' -print0 | xargs -0 -r grep -h 'Admitted' 2>/dev/null | wc -l || true)
if [[ "$admitted_cnt" -ne 0 ]]; then
    echo "ERROR: Found $admitted_cnt Admitted occurrence(s) in coq/*.v!" >&2
    exit 1
fi
echo "[verify_coq] Admitted check: 0 across all coq/*.v"

# 2. Checkout pinned ccz181078/busycoq + PR #126 (BB72, Individual72, CTL72, TC72)
mkdir -p "$(dirname "$WORKDIR")"
if [[ ! -d "$WORKDIR/.git" ]]; then
    echo "[verify_coq] Cloning $BUSYCOQ_URL into $WORKDIR..."
    git clone --no-checkout --filter=blob:none "$BUSYCOQ_URL" "$WORKDIR"
fi

cd "$WORKDIR"
if [[ "$(git rev-parse HEAD 2>/dev/null || true)" != "$BUSYCOQ_COMMIT" ]]; then
    git fetch --depth 1 origin "$BUSYCOQ_COMMIT"
    git checkout --force "$BUSYCOQ_COMMIT"
fi

echo "[verify_coq] Fetching pinned PR #126 ($PR126_COMMIT)..."
git fetch --depth 1 origin pull/126/head
got_pr126="$(git rev-parse FETCH_HEAD)"
if [[ "$got_pr126" != "$PR126_COMMIT" ]]; then
    echo "[verify_coq] Fetching exact PR #126 commit $PR126_COMMIT (HEAD moved to $got_pr126)..."
    git fetch --depth 1 origin "$PR126_COMMIT"
    git checkout "$PR126_COMMIT" -- verify/BB72.v verify/Individual72.v verify/TC72.v verify/CTL72.v
else
    git checkout FETCH_HEAD -- verify/BB72.v verify/Individual72.v verify/TC72.v verify/CTL72.v
fi

# 3. Build minimal BusyCoq prerequisites (no need to compile all BB(6) holdout files)
cd "$WORKDIR/verify"
COQ_FLAGS="$(cat _CoqProject)"
echo "[verify_coq] Building BusyCoq core prerequisites (jobs=$JOBS)..."
make Makefile.coq >/dev/null
make -f Makefile.coq -j"$JOBS" Individual.vo CTL.vo BackwardsReasoning.vo RRBA.vo Inductive.vo >/dev/null
coqc $COQ_FLAGS BB72.v
coqc $COQ_FLAGS Individual72.v
coqc $COQ_FLAGS CTL72.v

# 4. Copy repo coq/*.v and compile base files
find "$REPO_DIR/coq" -maxdepth 1 -name '*.v' -print0 | xargs -0 -r cp -t "$WORKDIR/verify/"
coqc $COQ_FLAGS FAR7_Base.v
[[ -f CTL7_Base.v ]] && coqc $COQ_FLAGS CTL7_Base.v
[[ -f BR7_Base.v ]] && coqc $COQ_FLAGS BR7_Base.v
[[ -f RRBA7_Base.v ]] && coqc $COQ_FLAGS RRBA7_Base.v
[[ -f CTL7_Decider_Base.v ]] && coqc $COQ_FLAGS CTL7_Decider_Base.v
[[ -f FAR7X_Base.v ]] && coqc $COQ_FLAGS FAR7X_Base.v
[[ -f IND7_Base.v ]] && coqc $COQ_FLAGS IND7_Base.v
[[ -f BEC7_Base.v ]] && coqc $COQ_FLAGS BEC7_Base.v
[[ -f SBC7_Base.v ]] && coqc $COQ_FLAGS SBC7_Base.v
[[ -f FAR7_Block2_Base.v ]] && coqc $COQ_FLAGS FAR7_Block2_Base.v
[[ -f BlockSim72.v ]] && coqc $COQ_FLAGS BlockSim72.v
[[ -f BlockBouncer72.v ]] && coqc $COQ_FLAGS BlockBouncer72.v

# 5. Select target shards
shopt -s nullglob
if [[ "$SAMPLE" -eq 1 ]]; then
    shards=()
    for sf in FAR7_000.v FAR7_079.v RRBA7_000.v BSIM7_000.v CTL7D_000.v FAR7X_000.v IND7_000.v BEC7_000.v SBC7_000.v; do
        [[ -f "$sf" ]] && shards+=("$sf")
    done
else
    shards=(FAR7_[0-9][0-9][0-9]*.v FAR7B2_[0-9]*.v RRBA7_[0-9]*.v BSIM7_[0-9]*.v BNC7_[0-9]*.v CTL7D_[0-9]*.v FAR7X_[0-9]*.v IND7_[0-9]*.v BEC7_[0-9]*.v SBC7_[0-9]*.v CTL7_[0-9][0-9][0-9]*.v BR7_[0-9][0-9][0-9]*.v Extra_FAR7_*.v Extra_CTL7_*.v)
fi
echo "[verify_coq] Compiling ${#shards[@]} shard(s) with coqc (jobs=$JOBS)..."

compile_one() {
    local f="$1"
    coqc $COQ_FLAGS "$f" >/dev/null 2>&1 || { echo "COQC_FAIL $f" >&2; exit 1; }
}
export -f compile_one
export COQ_FLAGS
printf '%s\n' "${shards[@]}" | xargs -P "$JOBS" -I {} bash -c 'compile_one "$@"' _ {}

# 6. Kernel verification via coqchk -norec (required for native_cast_no_check shards).
# RRBA7_*.v uses vm_cast_no_check, which is kernel-verified directly by coqc at Qed
# (matching visvirial/busy-beaver-7; running coqchk on RRBA maxT=40k triggers multi-GB RAM usage).
chk_shards=()
vm_shards=()
for f in "${shards[@]}"; do
    if [[ "$f" == RRBA7_* || "$f" == BSIM7_* || "$f" == BNC7_* || "$f" == CTL7D_* || "$f" == FAR7X_* || "$f" == IND7_* || "$f" == BEC7_* || "$f" == SBC7_* ]]; then
        vm_shards+=("$f")
    else
        chk_shards+=("$f")
    fi
done
if [[ "${#chk_shards[@]}" -gt 0 ]]; then
    echo "[verify_coq] Running kernel verification (coqchk -norec) on ${#chk_shards[@]} shard(s)..."
    check_one() {
        local f="$1"
        coqchk -R . BusyCoq -Q ./BigInt BigInt -norec "BusyCoq.${f%.v}" >/dev/null 2>&1 || { echo "COQCHK_FAIL $f" >&2; exit 1; }
    }
    export -f check_one
    printf '%s\n' "${chk_shards[@]}" | xargs -P "$JOBS" -I {} bash -c 'check_one "$@"' _ {}
fi
if [[ "${#vm_shards[@]}" -gt 0 ]]; then
    echo "[verify_coq] Skipping coqchk on ${#vm_shards[@]} RRBA7/BSIM7/BNC7/CTL7D/FAR7X/IND7/BEC7/SBC7 shard(s) (vm_cast_no_check kernel-verified by coqc at Qed)."
fi

# 7. Axiom audit on sample lemmas
if [[ -f FAR7_000.vo ]]; then
    cat > _chk_assump.v <<'EOF'
From BusyCoq Require Import FAR7_000.
Print Assumptions FAR7_000.nonhalt_000_00.
EOF
    echo "[verify_coq] Print Assumptions FAR7_000.nonhalt_000_00:"
    coqc $COQ_FLAGS _chk_assump.v 2>&1 | grep -vE '^(Warning:|While loading|\[|previously bound|ahead of time)' || true
    rm -f _chk_assump.*
fi

if [[ -f BlockSim72.vo ]]; then
    cat > _chk_assump_bsim.v <<'EOF'
From BusyCoq Require Import BlockSim72.
Print Assumptions BlockSim72.accel_halts.
Print Assumptions BlockSim72.accel_nonhalts.
EOF
    echo "[verify_coq] Print Assumptions BlockSim72.accel_halts / accel_nonhalts:"
    coqc $COQ_FLAGS _chk_assump_bsim.v 2>&1 | grep -vE '^(Warning:|While loading|\[|previously bound|ahead of time)' || true
    rm -f _chk_assump_bsim.*
fi

if [[ -f BlockBouncer72.vo ]]; then
    cat > _chk_assump_bnc.v <<'EOF'
From BusyCoq Require Import BlockBouncer72.
Print Assumptions BlockBouncer72.bounce_spec.
EOF
    echo "[verify_coq] Print Assumptions BlockBouncer72.bounce_spec:"
    coqc $COQ_FLAGS _chk_assump_bnc.v 2>&1 | grep -vE '^(Warning:|While loading|\[|previously bound|ahead of time)' || true
    rm -f _chk_assump_bnc.*
fi

if [[ -f IND7_000.vo ]]; then
    cat > _chk_assump_ind7.v <<'EOF'
From BusyCoq Require Import IND7_000.
Print Assumptions IND7_000.ind7_000_00.
EOF
    echo "[verify_coq] Print Assumptions IND7_000.ind7_000_00:"
    coqc $COQ_FLAGS _chk_assump_ind7.v 2>&1 | grep -vE '^(Warning:|While loading|\[|previously bound|ahead of time)' || true
    rm -f _chk_assump_ind7.*
fi

if [[ -f BEC7_000.vo ]]; then
    cat > _chk_assump_bec7.v <<'EOF'
From BusyCoq Require Import BEC7_000.
Print Assumptions BEC7_000.bec7_000_00.
EOF
    echo "[verify_coq] Print Assumptions BEC7_000.bec7_000_00:"
    coqc $COQ_FLAGS _chk_assump_bec7.v 2>&1 | grep -vE '^(Warning:|While loading|\[|previously bound|ahead of time)' || true
    rm -f _chk_assump_bec7.*
fi

if [[ -f SBC7_000.vo ]]; then
    cat > _chk_assump_sbc7.v <<'EOF'
From BusyCoq Require Import SBC7_000.
Print Assumptions SBC7_000.sbc7_000_00.
EOF
    echo "[verify_coq] Print Assumptions SBC7_000.sbc7_000_00:"
    coqc $COQ_FLAGS _chk_assump_sbc7.v 2>&1 | grep -vE '^(Warning:|While loading|\[|previously bound|ahead of time)' || true
    rm -f _chk_assump_sbc7.*
fi

total_lemmas=$(printf '%s\0' "${shards[@]}" | xargs -0 -r grep -hE '^Lemma (nonhalt|ctl|ctld|far7x|ind7|bec7|sbc7|rrba|farb2|br|bsim|bnc)_' | wc -l)
echo "[verify_coq] SUCCESS: ${#shards[@]}/${#shards[@]} shard(s) ($total_lemmas lemmas) verified (${#chk_shards[@]} coqchk -norec, ${#vm_shards[@]} coqc vm_cast_no_check, 0 Admitted)."
