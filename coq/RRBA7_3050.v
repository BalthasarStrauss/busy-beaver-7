(* RRBA7_3050.v — 1 machine-checked BB(7) RRBA proofs (shard 3050) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3050_00 : ~halts (TM_from_str "1RB---_1RC1RF_1RD0LF_1RE0LG_1LC0RA_1LD1RA_0LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
