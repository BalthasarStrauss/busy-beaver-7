(* RRBA7_1655.v — 1 machine-checked BB(7) RRBA proofs (shard 1655) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1655_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD---_1LE0RC_0LF0RA_1RE1LF_0RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
