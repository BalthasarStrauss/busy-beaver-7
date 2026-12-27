(* RRBA7_3013.v — 1 machine-checked BB(7) RRBA proofs (shard 3013) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3013_00 : ~halts (TM_from_str "1RB1RF_1RC1RA_1RD0LG_1RE0LG_1LB0RB_1LG---_1LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
