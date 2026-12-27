(* RRBA7_3308.v — 1 machine-checked BB(7) RRBA proofs (shard 3308) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3308_00 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD---_1RF0LE_1LF1LD_1RG0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
