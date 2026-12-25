(* RRBA7_834.v — 30 machine-checked BB(7) RRBA proofs (shard 834) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_834_00 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0LG_1LB0RE_---1RF_1LD0RG_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_01 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_0LG0LF_0RC0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_02 : ~halts (TM_from_str "1RB1RC_1LC0RG_1LD0LB_1LE1LC_1LF1LA_0RB---_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_03 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LC_0RB0RF_0RB0RF_1LG1RA_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_04 : ~halts (TM_from_str "1RB---_1LC0LD_1LD1RC_0RF1LE_1RE1LB_0RC0RG_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_05 : ~halts (TM_from_str "1RB1LA_1LC0RF_0RA0LD_0LE---_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_06 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD1RC_0RB1LE_1LF0LD_0LG1LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_07 : ~halts (TM_from_str "1RB---_1LC1LF_0LB0LD_1RE0RF_0RF0LA_1RG0LE_1LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_08 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RD1LB_0LE0RA_0RF1LF_1RG1LD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RC_1LF---_0LC0LE_1LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_10 : ~halts (TM_from_str "1RB0RG_1LC---_0LD0LC_1RD0RE_1LC0RF_0LB1LG_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_11 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RA0LD_0LE1RC_0LF1LF_0LB0RD_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_12 : ~halts (TM_from_str "1RB1LB_1LC0LA_0RE1LD_1RE0RG_1LG1RF_---1RC_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_13 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD1LE_1LC1LA_1RF1LE_---0RB_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_14 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG0LD_1LE0RE_0RB1RA_1RD1RF_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_15 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LC0LA_0RA1RE_1LF1LA_1LG0LE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_16 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD1LA_1LE1RD_---1LF_0LA0LB_0RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_17 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LD1RC_0RB1LF_0LA0LG_0LE0LD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_18 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1LF0LC_1RB0LD_1RF0RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_19 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LD0LD_0RE0LA_1RA0RG_0RB0LC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_20 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_0LE0LG_1LC0LE_1RB0RC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_21 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD1LG_1LE1RD_---1LF_0RA0LC_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_22 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_1RE0RD_1LA1RA_1RA1LG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_23 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RE_0RC1LA_0RF---_1LA1RA_1RF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_24 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LE0LF_---1RF_0LA1LG_1RB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_25 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LE1LD_0LB0LG_1RA1LA_0RA1LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_26 : ~halts (TM_from_str "1RB1LB_0RC1RG_0LD0RG_1LE0LA_---0LF_1LG1LD_1RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_27 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD1LG_0LE0RB_1LF0RD_1RB---_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_28 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LG1LA_1RF0LE_0RB1LE_1RB0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_834_29 : ~halts (TM_from_str "1RB1LG_1RC---_1LD1RF_1LE0RE_0RC1LC_1RA0LA_0LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
