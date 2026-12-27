(* RRBA7_3108.v — 1 machine-checked BB(7) RRBA proofs (shard 3108) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3108_00 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RF_1LE---_0LB1LA_0LD1RG_0LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
