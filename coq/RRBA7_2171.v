(* RRBA7_2171.v — 1 machine-checked BB(7) RRBA proofs (shard 2171) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2171_00 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LA_1RE1RB_0RF0LG_1LB0RD_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
