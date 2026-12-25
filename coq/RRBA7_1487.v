(* RRBA7_1487.v — 1 machine-checked BB(7) RRBA proofs (shard 1487) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1487_00 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD---_0RF1LE_1RG0LD_1LD1RA_1RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
