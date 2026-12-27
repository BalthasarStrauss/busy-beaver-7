(* RRBA7_3140.v — 1 machine-checked BB(7) RRBA proofs (shard 3140) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3140_00 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1RD_1RC0LG_0LE1RF_1LG1RA_0RF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
