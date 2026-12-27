(* RRBA7_2549.v — 30 machine-checked BB(7) RRBA proofs (shard 2549) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2549_00 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RD1LB_---1RE_1RF0RA_1RA0LG_0LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_01 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RC0RD_1LB1RD_---0LF_1RA1LF_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_02 : ~halts (TM_from_str "1RB1RG_0LC1RF_1RA0LD_1RC1LE_0RB0LA_0RG---_1LC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_03 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LE0LE_0LF0RF_0RG0RE_0LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_04 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RF_1LE1LB_0LA0LB_0LD1RG_0LD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_05 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RF_1LB0LE_0LG0RC_0LE1RE_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_06 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LD1LD_1RE1LA_1RB1RC_0RG1LB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_07 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LE_0LE1RG_0RF0LF_1LA0RD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RB_0LG1RA_0LF1RC_---1LE_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_09 : ~halts (TM_from_str "1RB0LE_1LC0RC_0RD1LD_0RA1RA_0LF1LG_0LG0RC_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LG0RB_1RE1LA_1LA1LF_---1LC_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_11 : ~halts (TM_from_str "1RB0LF_0RC1RC_0RD1RA_0LE1LE_1LA1RB_---1LG_0RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_12 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_1LE0RE_1LA1RA_0RC1LG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_13 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LD1LE_1RE0RB_1LG0LF_---1LC_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_14 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD1RB_1RC0LB_1LC1RF_1LG0RE_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_15 : ~halts (TM_from_str "1RB1LE_1LC1LB_0RD0LD_1RC1RA_1LG0LF_0LE0RG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_16 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD0LF_1LE1RA_1LC0RB_1LD1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_17 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD0RB_0LE1LA_0RA1LF_---0LG_1LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_18 : ~halts (TM_from_str "1RB1RB_1RC0LA_0LD1RG_---1LE_0LG1LF_1LA0LC_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_19 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RG_1LF0LD_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_20 : ~halts (TM_from_str "1RB1RD_0LC1RG_1RF1LD_1RA1LE_0RB0RF_---0LA_1LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_21 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD1RG_1LE1LB_1RA0LD_1LE1RE_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_22 : ~halts (TM_from_str "1RB---_0LC1RF_1LD0LB_1RD0LE_1LG1LF_1LE0RB_1RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_23 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0LF_1RE1RC_1LD0RG_0RA1LC_1LG1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_24 : ~halts (TM_from_str "1RB0LB_0LC1RA_---1LD_1LE0RF_1RF1LG_0RA1RF_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_25 : ~halts (TM_from_str "1RB0LB_1RC1LG_1RD---_1LE1RA_1LF0RF_0RD1LD_0LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_26 : ~halts (TM_from_str "1RB0LC_1LA1LG_1RD---_1RE0LB_1LD1LF_0LE1RG_1LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_27 : ~halts (TM_from_str "1RB0LD_0LC0RG_1LA1RD_1RE0LF_1RC0RC_1LE1LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_28 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF---_1LD0RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2549_29 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RF1LD_1LA0RC_1LF0LG_1RD0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
