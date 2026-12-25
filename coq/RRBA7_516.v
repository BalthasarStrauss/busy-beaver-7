(* RRBA7_516.v — 26 machine-checked BB(7) RRBA proofs (shard 516) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_516_00 : ~halts (TM_from_str "1RB0LF_0RC1LC_1RD1RC_1LE1RG_0RD0LA_1RD0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LG_0RD1RE_1LF1RB_1RC1LB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_0RF0RA_1RA---_1RE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_03 : ~halts (TM_from_str "1RB1LB_0RC1RC_1LD0RC_0RB0LE_1LF---_1LA0LG_0LD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_04 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_1RB0LC_0LF---_1RG0LG_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_05 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_1LE0LD_0LG1LF_1LD0RC_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_06 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA0RC_1RE1LE_1LC0LF_1LG0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_07 : ~halts (TM_from_str "1RB0RC_0RC0RE_1LD1RE_1LA0LF_1RG1RF_0LB0LF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_08 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RA0LD_1RC0LG_0RF---_1LG1LG_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_09 : ~halts (TM_from_str "1RB1RA_1RC1LE_1RD0RA_1LB0LF_---1LF_0RC1LG_1RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_10 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LD0LF_1RA0LE_0RE1LC_0LG1LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_11 : ~halts (TM_from_str "1RB---_1LC0RD_1LE1LA_1LF0RB_1LF0RC_0LB0LG_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_0RC1RD_1LE1RF_1LB0LB_---1RG_1RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_13 : ~halts (TM_from_str "1RB0RD_0LC---_0RC1LD_1LE0LF_1LF1LA_0RG0LC_1RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_14 : ~halts (TM_from_str "1RB0RE_0LC0LG_---1RD_1RE1LF_1RF1RA_1LD1LB_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_15 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LA_1RE0LF_1LA0RB_0LE0LF_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_16 : ~halts (TM_from_str "1RB1RD_0RC0LE_0RD1LG_1LE1RA_1LF1LC_1RB---_1RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_17 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1RG_0RE0LE_0LA1LF_0RA1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_18 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD---_0LE0LD_1RE0RF_1LD0RG_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_19 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LD1LD_1LE---_1RB0LF_1LG0RG_1RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_20 : ~halts (TM_from_str "1RB0RB_0LC0LG_1RE1RD_0RB---_1LF0RC_1LA0LE_1LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_21 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RA0LD_1RA0LE_0RB0LF_0RF1RB_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_22 : ~halts (TM_from_str "1RB---_0LC1RD_1LG1LA_1LE0RF_1LC1LD_0LC1RD_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_23 : ~halts (TM_from_str "1RB1RC_0LC0RA_0LE0RD_1LE1LA_1LF1LG_0RD1LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_24 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RF_1LE0RF_1LG1LC_0LE1RA_0LC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_516_25 : ~halts (TM_from_str "1RB0RE_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
