(* RRBA7_812.v — 30 machine-checked BB(7) RRBA proofs (shard 812) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_812_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LC0LE_0LF1LD_0RA---_0RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_01 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE0RG_1LB0RB_1LE1RA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_02 : ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_1RE0LB_1RG1RF_0RC1RB_0LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_03 : ~halts (TM_from_str "1RB0LD_0RC0RC_1LD1RC_0LE1LF_0RA0RC_1LG1LA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD0LG_0RE0LE_0RA1LA_1LG1RE_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_05 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RB_---1LE_0LA0LB_1RA1LF_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_06 : ~halts (TM_from_str "1RB0RG_0RC1LG_0RD1RC_1LE0RF_0LB---_1LF0LA_1LE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_07 : ~halts (TM_from_str "1RB0RF_0LC1LE_1LB1LD_1LA1LF_1RF1RA_---1RG_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_08 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LG1LD_0LE1RB_1RF---_1RD0RD_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_09 : ~halts (TM_from_str "1RB0RF_1RC---_1RD1LG_1LE1RA_0RF0LE_0RC1LC_0RF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_10 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD1LA_0RE0LF_1LE1RA_1RC0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_11 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD0RG_1LE1RC_0LA0LE_0LE0RB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_12 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RF0LD_0RD1LE_1LB0LC_1RB1RA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_13 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LG1LD_1RE0LF_---1RD_0RF1LA_1RF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_14 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RF_1LB1LA_0LD1LD_0RA1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_15 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RC_1LE1RC_1LG0LA_1LB1RB_0LD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_16 : ~halts (TM_from_str "1RB0LG_0RC1RG_0RD1LA_0RE0RE_0RF---_1LF0LG_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_17 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LE_0LE1LD_0LF1LA_1LB---_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_18 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LB_1LE0LC_1LF---_1RA1LA_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_19 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RA0LD_1RE1LA_1RF1LC_1LB0RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_20 : ~halts (TM_from_str "1RB1LB_0LC---_0RC1RD_1LE1RF_0RA1LF_1LG0RD_1RF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_21 : ~halts (TM_from_str "1RB1LB_0LC0RG_1LD1RC_1LE0LD_0LF0LA_1LG---_0RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_22 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LD_0RC0RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_23 : ~halts (TM_from_str "1RB---_0LC1LG_1RD0RD_0RE1LF_1LD1RE_0LA0LB_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_24 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LB_1LA0LG_0LD1RF_0RC0RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_25 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LF1RD_---0RE_0RB0RG_0LG0LA_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_26 : ~halts (TM_from_str "1RB0LF_0RC0LE_0RD1RA_1LE---_1LE0LA_0LG1RD_0RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_27 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_0LD1RE_0RB1RB_0LA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_28 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD1LD_1RB1LB_1RA0RF_0LB0LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_812_29 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LA_1RA1RF_1RD1RG_0LA1LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
