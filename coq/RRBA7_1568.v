(* RRBA7_1568.v — 1 machine-checked BB(7) RRBA proofs (shard 1568) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1568_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1RG_0RF---_0RD0RB_1RD0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
