(* RRBA7_028.v — 5 machine-checked BB(7) RRBA proofs (shard 28) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_028_00 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0LE_1LE1LA_1RC0LF_1LG1LD_1LC0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_028_01 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RA_0RB0LE_0LC0LF_1RG0LG_0RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_028_02 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RA_0RB0LE_0LG1LF_1RF0RD_1LD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_028_03 : ~halts (TM_from_str "1RB---_1RC0RF_0RD1RC_1LE0LG_0RF1LD_0RA1RG_0LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_028_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1LB0LE_0LA1LF_1LG0LD_1LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
