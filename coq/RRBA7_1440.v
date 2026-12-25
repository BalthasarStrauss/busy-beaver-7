(* RRBA7_1440.v — 1 machine-checked BB(7) RRBA proofs (shard 1440) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1440_00 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD1RB_1LE---_0RE1LF_0RB1LG_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
