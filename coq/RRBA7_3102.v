(* RRBA7_3102.v — 1 machine-checked BB(7) RRBA proofs (shard 3102) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3102_00 : ~halts (TM_from_str "1RB0RG_0RC0RC_0LD---_1LE0RF_1LF0LF_0RG1LC_1LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
