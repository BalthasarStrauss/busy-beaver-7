(* RRBA7_842.v — 24 machine-checked BB(7) RRBA proofs (shard 842) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_842_00 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RG_1LG0RA_1RG---_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_01 : ~halts (TM_from_str "1RB---_1LC0LG_0LD1LB_0RE0RC_1RE0RF_1LD1RF_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_02 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LB1RC_0LE0LG_---0RF_0RF1LC_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_03 : ~halts (TM_from_str "1RB1LD_0LC---_0RC1RD_1LE1RF_0RA1LF_1LG0RD_1RF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_04 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD1RA_1LE0LC_0RG0LA_---0RB_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_05 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LD0LC_0RE1LG_---0RA_0RB0RA_0LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_06 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RF1RE_0LE1LC_1RF0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_07 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE0LD_0LG1LF_1LD0LG_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_08 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1RC_1LE1LB_0LA1LD_0LG1LE_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_09 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LE1LA_1LG1RC_0RA1LF_---0LG_1LC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_10 : ~halts (TM_from_str "1RB1LC_1LA---_0LD1LF_1RE0RE_0RF1LA_1RG0LE_1LE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_11 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RE0LD_0RE1LF_0RA---_1LG0LC_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_12 : ~halts (TM_from_str "1RB1RB_0LC1RG_1LC0LD_1LE1LG_0LF1LA_0RA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_13 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RA0LD_1RE0LG_1RF1LF_1RB1RD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_14 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RG_0RA1LE_1RA0LF_0RB1LD_1LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_15 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RB0LD_0RE1LA_1RC---_1RB0LC_0LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_16 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LB_1RA0LD_1LG0LA_0LE1RB_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RA0LD_0RE1LC_1RE0RA_1LF1RG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_18 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_1LC0RA_1LF1LC_1RA0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_19 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_1LB0LF_0RF1LG_1RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_20 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1RE0LF_1LD0RB_1LG1LD_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_21 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD1RA_1LE1LF_0RG0LD_0RA0RE_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_22 : ~halts (TM_from_str "1RB1LC_0LA1RD_0RB0LE_1LE0RB_1LF1LD_1LG1LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_842_23 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_1RE0RG_1LF1RB_0RC1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
