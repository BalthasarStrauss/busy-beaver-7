(* RRBA7_3209.v — 1 machine-checked BB(7) RRBA proofs (shard 3209) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3209_00 : ~halts (TM_from_str "1RB1RC_1RC1RA_1LD1RG_1RF0LE_1LF1LD_0LC0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
