(* RRBA7_3243.v — 1 machine-checked BB(7) RRBA proofs (shard 3243) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3243_00 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LD1LE_0LA0RB_0RF---_1LE1RG_0RD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
