(* RRBA7_872.v — 30 machine-checked BB(7) RRBA proofs (shard 872) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_872_00 : ~halts (TM_from_str "1RB0LE_0RC1RD_0RD1LG_1LE1RB_1LF1LC_0LB---_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1LA_0RB1LA_1RB---_1LG0LD_1RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_02 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD1RA_1LE---_0RG0LA_1LC1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_03 : ~halts (TM_from_str "1RB0LG_0LC1LA_1LF0LD_1LE0RF_1LB---_0RD1RF_1RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_04 : ~halts (TM_from_str "1RB0LG_1LC0RC_0LE1RD_0RF0RC_1RF1RG_0RB---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_05 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1LE_0LA0LC_1LF1RA_0LB0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_06 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_1LB0LE_---1LF_1RB1LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_07 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RE_1RA1LF_0RB---_0LG0RA_0RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_08 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1LD_0LE1LF_1LB0RC_1LG0LC_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_09 : ~halts (TM_from_str "1RB1LB_0RC1LE_0RD1RC_1LA1RF_---1LD_0RG0LD_0RB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_10 : ~halts (TM_from_str "1RB1LE_0RC1LB_1RD1RG_0LA1LF_1LD0RB_0LE---_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_11 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RF_1RA0LA_1LB0LG_0LA1RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_12 : ~halts (TM_from_str "1RB1LF_1LC---_1LD0RC_1RE0LA_1LG1RC_0LD0LF_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_13 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1LE1LA_0RD0LF_0LC0RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_14 : ~halts (TM_from_str "1RB1RA_1LC1LA_0RD0LD_0RA1LE_---0LF_0LG1RF_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_15 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RG_1LE0RD_0LC1LF_0LE1LG_0RC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_16 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RE0LD_0RC0LG_1RA1LF_0RC0LC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_17 : ~halts (TM_from_str "1RB1RG_1LC1RE_0RB1LD_1RB0LF_1RA0LC_1RC1LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_18 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0LA_1LB0RD_0LC1LF_1RD0LG_0RF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_19 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1RC_1LF1LE_1LA0RE_0LC1RG_1LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_20 : ~halts (TM_from_str "1RB---_1LC1LE_0RD1RD_1RF0LB_0LF0LA_1LG0RG_0RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_21 : ~halts (TM_from_str "1RB0LB_0RC1LC_0RD1LG_0RE---_1LE1RF_1RA0LC_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_22 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1RD_1RE0LF_1RA1RC_0LG0LE_0LD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_23 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LG_1RE---_1LB0RF_0LB1RE_1LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_24 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LA1RD_0RC0RB_1LF1RA_---0LG_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_25 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LG0LD_1LA0RF_0LF1RD_0RA---_1RG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_26 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1LD_1RB1LA_0LF---_1RG0RG_0RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_27 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_1LE0LB_1RD0LG_1RC1LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_28 : ~halts (TM_from_str "1RB0LE_1LC0LB_0RD1LA_1LB0RE_0LF1LG_0RG0RF_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_872_29 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1LA_1LE1RD_0RG1LC_0LA1RD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
