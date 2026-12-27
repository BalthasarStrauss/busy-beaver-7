(* RRBA7_3400.v — 1 machine-checked BB(7) RRBA proofs (shard 3400) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3400_00 : ~halts (TM_from_str "1RB0RB_0RC0LD_1LB1RC_1LE1RB_1RD0LF_0LB1LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
