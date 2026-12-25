(* RRBA7_126.v — 30 machine-checked BB(7) RRBA proofs (shard 126) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_126_00 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_1RE0LG_1RA0LB_1RE---_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_01 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_1RE0LG_1RA1RA_1RE---_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_02 : ~halts (TM_from_str "1RB0RG_0RC0RG_1LD1LE_0LC1LA_1RF0LG_1LC0RF_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RF0RD_0LB1LE_0LD---_1RD0RF_0LG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_04 : ~halts (TM_from_str "1RB1LA_1RC0LF_1RD0LA_0RE0LE_1LB0RG_1LD0LF_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_05 : ~halts (TM_from_str "1RB1LB_0RC0RB_1LD1RB_0LE---_0LF1LE_1LG0RA_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_06 : ~halts (TM_from_str "1RB1LB_1LC0LF_1RD0RD_1LE1RD_1LA1RC_1LG0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_07 : ~halts (TM_from_str "1RB1LB_1LC1RF_---0RD_0RB0LE_1LA0LB_1RG1LD_1RE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_08 : ~halts (TM_from_str "1RB1LB_1RC0RD_0LD1LF_0RE1RE_0LF0RG_---1LG_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_09 : ~halts (TM_from_str "1RB1LC_0LC0RF_1LE1LD_1LB---_1LA0RG_1LC0RE_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_10 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LD0RB_0RE0LG_---1RF_1LG1RG_1LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_11 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB1LF_1RA0RE_1LB1RD_0LC0LG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_12 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA0RE_1LC1LB_1RC1RF_0RG1RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_13 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD---_0RE0LG_1LE1RF_1RA1LD_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_14 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_0RC0LC_0LF---_1RG0LG_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_15 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_1RB0LC_0LF---_1RG0RG_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_16 : ~halts (TM_from_str "1RB1LD_1RC1LD_0RD1RB_1RE0LA_1LA0RF_0RG1LE_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_17 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD---_1LA1RF_0RF1LF_1RG0LB_1RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_18 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LE_0LA0RB_1LA0LF_0LG0RE_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_19 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RB_1LA1RG_0LB1LF_---0LA_0RC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_20 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LD1RC_0LG1LA_0LF0LD_1RE1RC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_21 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0RA_1LE1RB_0LA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_22 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RG0LD_0LE1LA_1RA---_1LB0LC_0RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_23 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_0RD0RB_1RG1RB_1RC0LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_24 : ~halts (TM_from_str "1RB1LF_1RC0LE_1LD0RB_1LG1LE_1RA0LF_1RF0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_25 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD1RB_1LC1LE_1RC0LA_---1LB_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_26 : ~halts (TM_from_str "1RB1LG_0LC0RA_---0LD_1RE0RE_0RF1LB_1LE1RF_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_27 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RG_0LE1RF_---0LF_1LG1RC_1LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_28 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0RF_1LE---_1RF0LE_1LF1RA_1LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_126_29 : ~halts (TM_from_str "1RB1RA_1LC0LG_1LF0LD_0RD1LE_1LB0LC_0RG1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
