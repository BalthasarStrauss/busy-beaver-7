(* RRBA7_304.v — 18 machine-checked BB(7) RRBA proofs (shard 304) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_304_00 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RC_1LD0LE_1LG1LF_1LA0LG_0RB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_01 : ~halts (TM_from_str "1RB0RC_0LC---_1RA1RD_1LE0RG_0LF0LE_1RF0RD_0LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RG1RD_1LB1LE_1LA0LE_1RA1LD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_03 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0RD_1LA1LE_1LF0RG_1RC1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RA_1RB0LE_0RF1LF_0RA0LD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_05 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD1LB_1RA0RF_---1RF_0RG0RG_0LB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_06 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RF_1LE0LD_1LB1LA_1LD0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_07 : ~halts (TM_from_str "1RB---_1LC1RC_1LD0RD_1RG1LE_0LF1RF_1RA0LC_0RB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LG_1LE0RC_1LC0RF_1RA1LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_09 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_---1RE_0LF1RB_1RF1LG_0LA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_10 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RE_1RE1LA_1LF1RG_1LA0RE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_11 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RC_1LE1LG_---1LF_1LG1LB_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_12 : ~halts (TM_from_str "1RB0RG_0LB0RC_1RD---_1RE1LE_1LF0RA_0LD1LD_0LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_13 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_1LB0RF_0RE1LG_0LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_14 : ~halts (TM_from_str "1RB1RF_0RC1RA_0RD1RE_1LE---_1LE0LF_0LG0LE_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_15 : ~halts (TM_from_str "1RB0LC_1LA1RC_1RD0LF_1RE1RE_0RA1RB_---1LG_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_16 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB0RF_1RG0LF_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_304_17 : ~halts (TM_from_str "1RB0RB_1RC1RG_1LD1LF_1RA1LE_---0LA_0RB1LC_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
