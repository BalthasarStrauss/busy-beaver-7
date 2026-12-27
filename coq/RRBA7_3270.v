(* RRBA7_3270.v — 1 machine-checked BB(7) RRBA proofs (shard 3270) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3270_00 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RF_1RE0RB_0LC---_1LC1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
