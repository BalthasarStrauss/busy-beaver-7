(* RRBA7_2025.v — 1 machine-checked BB(7) RRBA proofs (shard 2025) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_2025_00 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RE1RD_1RG0RC_1LF0RA_1LA1LF_---0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
