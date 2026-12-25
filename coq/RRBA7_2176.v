(* RRBA7_2176.v — 1 machine-checked BB(7) RRBA proofs (shard 2176) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2176_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_0LB0LE_1RB0RC_0RG0RF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
