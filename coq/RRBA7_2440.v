(* RRBA7_2440.v — 1 machine-checked BB(7) RRBA proofs (shard 2440) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2440_00 : ~halts (TM_from_str "1RB1RB_0RC---_1LD1RD_1RE0LF_0RF1RC_1RC1LG_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
