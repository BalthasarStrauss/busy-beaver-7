(* RRBA7_1048.v — 1 machine-checked BB(7) RRBA proofs (shard 1048) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1048_00 : ~halts (TM_from_str "1RB0RB_1RC1LE_0RD0RF_1LE---_0LF0LG_0RA1RD_0LF1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
