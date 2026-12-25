(* RRBA7_1235.v — 1 machine-checked BB(7) RRBA proofs (shard 1235) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1235_00 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD0RC_1RE1RA_1LF0RG_0LB0RB_---0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
