#!/usr/bin/env bash
# Reproducible Coq 8.20.1 verification for Andrew Ducharme's 6 isolated branch holdout lists.
# Usage:
#   ./verify_andrew_coq.sh                                    # verify all 6 lists in full
#   ./verify_andrew_coq.sh --sample                           # fast smoke check (1 shard/family per list)
#   ./verify_andrew_coq.sh --list halters_branch_holdouts_120 # verify only 1 list
#   ./verify_andrew_coq.sh --jobs 8 --workdir ../.busycoq_build
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
BUSYCOQ_URL="https://github.com/ccz181078/busycoq.git"
BUSYCOQ_COMMIT="2e0977966d89c5434b93f982351697a19179f8bb"
PR126_COMMIT="5f6d82967417098d2020c8e5cc1f6f33a53a9add"

JOBS=8
WORKDIR="$SCRIPT_DIR/../.busycoq_build"
SAMPLE=0
ONLY_LIST=""

while [[ $# -gt 0 ]]; do
    case "$1" in
        --jobs) JOBS="$2"; shift 2 ;;
        --workdir) WORKDIR="$2"; shift 2 ;;
        --sample) SAMPLE=1; shift ;;
        --list) ONLY_LIST="$2"; shift 2 ;;
        -h|--help)
            echo "Usage: $0 [--list SUBDIR] [--sample] [--jobs N] [--workdir DIR]"
            exit 0 ;;
        *) echo "Unknown option: $1" >&2; exit 1 ;;
    esac
done

command -v coqc >/dev/null 2>&1 || { echo "ERROR: coqc not found in PATH (requires Coq 8.20.x)." >&2; exit 1; }
command -v coqchk >/dev/null 2>&1 || { echo "ERROR: coqchk not found in PATH." >&2; exit 1; }
command -v git >/dev/null 2>&1 || { echo "ERROR: git not found in PATH." >&2; exit 1; }

if [[ -n "$ONLY_LIST" ]]; then
    TARGET_LISTS=("$ONLY_LIST")
else
    TARGET_LISTS=(
        "7x2_branch_holdouts_35309"
        "halters_branch_holdouts_120"
        "halt_ext_branch_holdouts_264"
        "halters_branch_gen2_partial_holdouts_221"
        "gen3_holdouts_11276"
        "gen4_holdouts_4620"
    )
fi

echo "[verify_andrew_coq] $(coqc --version | head -n 1)"

mkdir -p "$(dirname "$WORKDIR")"
if [[ ! -d "$WORKDIR/.git" ]]; then
    echo "[verify_andrew_coq] Cloning $BUSYCOQ_URL into $WORKDIR..."
    git clone --no-checkout --filter=blob:none "$BUSYCOQ_URL" "$WORKDIR"
fi

cd "$WORKDIR"
if [[ "$(git rev-parse HEAD 2>/dev/null || true)" != "$BUSYCOQ_COMMIT" ]]; then
    git fetch --depth 1 origin "$BUSYCOQ_COMMIT"
    git checkout --force "$BUSYCOQ_COMMIT"
fi

git fetch --depth 1 origin pull/126/head
got_pr126="$(git rev-parse FETCH_HEAD)"
if [[ "$got_pr126" != "$PR126_COMMIT" ]]; then
    git fetch --depth 1 origin "$PR126_COMMIT"
    git checkout "$PR126_COMMIT" -- verify/BB72.v verify/Individual72.v verify/TC72.v verify/CTL72.v
else
    git checkout FETCH_HEAD -- verify/BB72.v verify/Individual72.v verify/TC72.v verify/CTL72.v
fi

cd "$WORKDIR/verify"
COQ_FLAGS="$(cat _CoqProject)"
if [[ ! -f BB72.vo || ! -f Individual72.vo || ! -f CTL72.vo || ! -f RRBA.vo ]]; then
    echo "[verify_andrew_coq] Building BusyCoq core prerequisites (jobs=$JOBS)..."
    make Makefile.coq >/dev/null
    make -f Makefile.coq -j"$JOBS" Individual.vo CTL.vo BackwardsReasoning.vo RRBA.vo Inductive.vo >/dev/null
    coqc $COQ_FLAGS BB72.v
    coqc $COQ_FLAGS Individual72.v
    coqc $COQ_FLAGS CTL72.v
fi

compile_one() {
    local f="$1"
    coqc $COQ_FLAGS "$f" >/dev/null 2>&1 || { echo "COQC_FAIL $f" >&2; exit 1; }
}
export -f compile_one
export COQ_FLAGS

for sub in "${TARGET_LISTS[@]}"; do
    COQ_SRC="$SCRIPT_DIR/$sub/coq"
    [[ -d "$COQ_SRC" ]] || { echo "ERROR: missing $COQ_SRC" >&2; exit 1; }

    echo "[verify_andrew_coq] === $sub ==="
    (cd "$COQ_SRC" && sha256sum -c --quiet SHA256SUMS)
    adm=$(find "$COQ_SRC" -maxdepth 1 -name '*.v' -print0 | xargs -0 -r grep -h 'Admitted' 2>/dev/null | wc -l || true)
    [[ "$adm" -eq 0 ]] || { echo "ERROR: found $adm Admitted in $sub" >&2; exit 1; }

    TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/verify_andrew_${sub}_XXXXXX")"
    cp -a "$WORKDIR/verify/." "$TMP_DIR/"
    find "$COQ_SRC" -maxdepth 1 -name '*.v' -print0 | xargs -0 -r cp -t "$TMP_DIR/"

    (
        cd "$TMP_DIR"
        for base in FAR7_Base.v RRBA7_Base.v CTL7_Base.v CTL7_Decider_Base.v FAR7X_Base.v BlockSim72.v BlockBouncer72.v; do
            [[ -f "$base" ]] && coqc $COQ_FLAGS "$base" >/dev/null
        done
        shopt -s nullglob
        if [[ "$SAMPLE" -eq 1 ]]; then
            shards=()
            for pat in 'FAR7_[0-9]*.v' 'RRBA7_[0-9]*.v' 'BSIM7_[0-9]*.v' 'CTL7D_[0-9]*.v' 'FAR7X_[0-9]*.v' 'BNC7_[0-9]*.v'; do
                matches=( $pat )
                [[ "${#matches[@]}" -gt 0 ]] && shards+=("${matches[0]}")
            done
        else
            shards=(FAR7_[0-9]*.v RRBA7_[0-9]*.v BSIM7_[0-9]*.v CTL7D_[0-9]*.v FAR7X_[0-9]*.v BNC7_[0-9]*.v)
        fi
        echo "[verify_andrew_coq] $sub: compiling ${#shards[@]} shard(s) (jobs=$JOBS)..."
        printf '%s\n' "${shards[@]}" | xargs -P "$JOBS" -I {} bash -c 'compile_one "$@"' _ {}

        for f in "${shards[@]}"; do
            if [[ "$f" == FAR7_* ]]; then
                coqchk -R . BusyCoq -Q ./BigInt BigInt -norec "BusyCoq.${f%.v}" >/dev/null 2>&1 || { echo "COQCHK_FAIL $sub/$f" >&2; exit 1; }
            fi
        done
        echo "[verify_andrew_coq] $sub: OK (${#shards[@]} shard(s), SHA256 OK, 0 Admitted)"
    )
    rm -rf "$TMP_DIR"
done

echo "[verify_andrew_coq] SUCCESS: all ${#TARGET_LISTS[@]} list(s) verified."
