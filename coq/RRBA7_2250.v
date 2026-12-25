(* RRBA7_2250.v — 1 machine-checked BB(7) RRBA proofs (shard 2250) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2250_00 : ~halts (TM_from_str "1RB1RB_1RC1RA_1LD1RF_0RC1LE_1LB0LD_1RG0RB_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
