(* RRBA7_3135.v — 1 machine-checked BB(7) RRBA proofs (shard 3135) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3135_00 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD1LF_1RE---_0LC0RB_1LG1RF_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
