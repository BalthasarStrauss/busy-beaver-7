(* RRBA7_3504.v — 30 machine-checked BB(7) RRBA proofs (shard 3504) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3504_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LF0LE_1LA1LA_1LG1RB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_01 : ~halts (TM_from_str "1RB1LF_0RC1LC_1LD1RE_1LB0RA_0RG0RA_0LA0LD_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_02 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD---_1RG1RE_1RD0LF_0RA1LE_1LF1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_03 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD1LD_1RA0LE_0RF1LD_1RF0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_04 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LD---_1RA0LE_1RC1LF_0RB1LA_0RD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_05 : ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1LE0RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_06 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0RA_1LF0LE_1LD0RB_1RE0LG_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_07 : ~halts (TM_from_str "1RB0LB_1RC0LC_0LD0RA_0LE1LC_1LB0RF_0RG1LE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_08 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LB1RF_---0LE_1RA0LF_0RG1LA_1RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_09 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LD1LC_---0LE_1RF1LF_0RG0LB_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LG_1LF1LE_1LD0RB_0LC1LA_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_11 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LA1RF_1LC1LE_0RC0LB_0RG---_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_12 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RD0RD_1LB0RF_0RC1LE_1LG1RF_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_13 : ~halts (TM_from_str "1RB0LE_1LC1LA_1RD0LB_---0RE_1RF1LG_1RF0RA_0LG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_14 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD1RB_1LE0LA_1LA1LE_0RB1LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_15 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE1RD_1LA1RA_1RE1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_16 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD0RB_---1LE_0LB1RC_1LA1RA_1LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_17 : ~halts (TM_from_str "1RB0RB_1LC1RC_1LE1RD_0LF1LA_1LD1LC_0RA1LG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_18 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LE1LA_1LG1RC_1LA1LF_---0LG_1LC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_19 : ~halts (TM_from_str "1RB0RD_1LC---_0LF1LD_1LE0RG_1LC1LF_1RD0RG_0LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_20 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LD1LB_1RE1LF_0RA0RC_1RG0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_21 : ~halts (TM_from_str "1RB0RE_0LC1RE_1LD0RB_1LA0LD_1RF1RC_1RG1LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_22 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RE0RD_1RC1LB_1LG1LF_0LC---_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_23 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_0LA1RE_0LF1RB_1LG1LD_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_24 : ~halts (TM_from_str "1RB1LC_1LA1RC_0LD1RG_1LE0RE_0RF0LA_---1RA_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_25 : ~halts (TM_from_str "1RB1LC_1RC0RF_0LD1RB_0LE1LE_1RE0RA_1RG---_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_26 : ~halts (TM_from_str "1RB1LF_0LC1RD_1RE1LD_0LC0RG_1LA1RE_1LC1LA_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_27 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LE0LD_1RD1RB_0LF---_1LF1RA_0RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_28 : ~halts (TM_from_str "1RB---_1LC0LB_0RE1LD_1RE0LC_1RF1RD_0RA0RG_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3504_29 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LB_1RE0LA_0RF1LF_1LB1RG_0RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
