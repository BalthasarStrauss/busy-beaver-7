(* RRBA7_1090.v — 1 machine-checked BB(7) RRBA proofs (shard 1090) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1090_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD1LB_1LE1LG_0RB0LC_0LD1RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
