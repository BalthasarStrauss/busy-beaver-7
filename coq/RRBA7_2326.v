(* RRBA7_2326.v — 30 machine-checked BB(7) RRBA proofs (shard 2326) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2326_00 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RF1LD_1LE---_1LA1LG_0RG1RG_0RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF0LD_1LA0LD_1RA1LB_1RG0RC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_02 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG1LD_0RB---_0LF0RF_1LA1LG_1LF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RE_1LA0LG_0RC1LF_0LB0LD_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_04 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD0RF_0LE1RB_1RC0LF_1LA1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA0LG_0RE1LE_1RB0LF_1LG1RD_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1RA_1RE0LF_1LA0LC_0LG1RD_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_07 : ~halts (TM_from_str "1RB0LF_0LC1RE_0RC1RD_0RE1LG_1RF1RA_0LG1LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_08 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RA_1LE1LC_0RG0LA_---1LE_1RD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_09 : ~halts (TM_from_str "1RB0LG_0RC1RF_0RD1LA_0LD1RE_0RF---_1LA1RA_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_10 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0RD_---1LE_1LB1RF_1LA0RE_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_11 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LC0LD_---1LE_1RB0LF_0RA1LA_1LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_12 : ~halts (TM_from_str "1RB0RA_0LC0LF_0LD1LC_1RD1LE_---1RA_1LG1LF_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_13 : ~halts (TM_from_str "1RB0RC_1LA1LF_1RF1LD_0LE0LA_1RC1LG_1LB1RD_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_14 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RA0LB_1LE---_1RE0RF_0LF0LG_1LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_15 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LF0LG_1LC0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_16 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LA1LA_0RE1LE_---0RF_1RA0RG_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_17 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD1LA_1LE0RG_0RF1RE_---0LB_1RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_18 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD1RB_0LE1LE_1RE0RA_1RG---_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_19 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RG0LE_0LF1LA_0LG---_1LA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_20 : ~halts (TM_from_str "1RB1LD_1LC---_1LD0LC_1RE0RF_0LG1RF_1RA1RG_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_21 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0RA_1LE1LC_0LA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_22 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA1LD_1RB1LB_1RD1RF_0LA0RC_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_23 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD1RD_0LA0LE_1LG1LF_0RG0LB_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_24 : ~halts (TM_from_str "1RB1RA_0RC1RE_1LD1RF_0LE0LB_1LA0LC_1LG0RC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_25 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA1LD_0RF0RE_1LC0LE_1LE1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_26 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD0RA_1RE---_1RA0LF_1RD1LB_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_27 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA0LB_1LE0LD_1RG1LF_0RD1RF_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_28 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RA1LD_1RA0LE_0RA1LF_1RF0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2326_29 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD1RB_1RA1LE_---0LF_0LG0RA_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
