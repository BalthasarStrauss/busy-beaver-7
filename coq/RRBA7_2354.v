(* RRBA7_2354.v — 1 machine-checked BB(7) RRBA proofs (shard 2354) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2354_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0LE1LA_1RF1RF_0RE0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
