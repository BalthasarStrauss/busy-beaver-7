(* RRBA7_3113.v — 1 machine-checked BB(7) RRBA proofs (shard 3113) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3113_00 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LD0LD_1RE1LB_0LA0RB_0LB---_1LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
