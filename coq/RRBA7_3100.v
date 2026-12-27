(* RRBA7_3100.v — 1 machine-checked BB(7) RRBA proofs (shard 3100) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3100_00 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1RA_1LE1LG_0LG1LF_1LD0RC_1RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
