(* RRBA7_1694.v — 30 machine-checked BB(7) RRBA proofs (shard 1694) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1694_00 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RD1LE_1RB0RC_0LF1LA_0LG1LF_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_01 : ~halts (TM_from_str "1RB1LE_1RC0RE_1RD1LF_1LB0RC_0RG1LD_0LC0LB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_02 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LE_0RA0LC_1LC0RG_1LE---_1RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_03 : ~halts (TM_from_str "1RB---_0LC1RF_1LA1LD_0LE1RB_1RF1LF_1LG0RD_1LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_04 : ~halts (TM_from_str "1RB0LB_0LC1LD_0RC1RD_1LE1RF_0LG1LF_1LA0RD_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1LB_0RA1LG_0LF0LD_1LA---_1RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_06 : ~halts (TM_from_str "1RB0LC_1RC0LE_0RD1RD_1LB1RF_0LF0RF_1RA0LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_07 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RG_1LB1RB_0RG1LF_0LA0LF_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_08 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RF_0RB0LE_0RD0LD_0LG---_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_09 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0RD_0LF1LA_0LC0LD_1RA0LG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_10 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RF1LD_0LE1LG_0LB1LE_1RB0RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_11 : ~halts (TM_from_str "1RB0RF_0LC1LE_1LB1RD_1LC0RD_1RA1LD_1RG1RE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_12 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0RA_1LE0RF_1RA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_13 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RA0LD_0RD1RE_1LA0RF_1LG0LC_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_14 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RC0RG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_15 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LE1LD_1LA0RF_1RD0LD_0RG0LA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_16 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1LG_1LE0LG_0RD1LF_1LC0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_17 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_1RC1LB_1LG1LF_0LA1LD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_18 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE0RG_1LB0RB_1LE1RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_19 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1RA_1RE0LA_0RF1LD_1RG---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_20 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD0LB_1LE1RC_0LD1LF_1LG0RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_21 : ~halts (TM_from_str "1RB---_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_22 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RA_1LE1LC_0RG0LA_---1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_23 : ~halts (TM_from_str "1RB1RA_1LC0LF_---0RD_1RF1LE_1LD0LG_1LB0RA_0RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_24 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RG_1LF1RD_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_25 : ~halts (TM_from_str "1RB---_0LC1RF_1RB1LD_1LE0LG_1LA1LC_1LG0RB_1LE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_26 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1RE_0LE1LF_1RF0RF_1RA0RA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_27 : ~halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LA1LG_1RF0LF_0LB1RG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_28 : ~halts (TM_from_str "1RB1RD_0LC0RF_1RG1LD_1RA0LE_0RC1RF_0LC---_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1694_29 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RF_1LB1LE_1LD0LG_1RA0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
