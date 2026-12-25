(* RRBA7_720.v — 30 machine-checked BB(7) RRBA proofs (shard 720) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_720_00 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LB0LE_0LA1LF_1LG0RB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_01 : ~halts (TM_from_str "1RB0RE_1LC1RC_0RA0LD_0LE0LF_1LA0RA_---0LG_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_02 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1RF_1LE0RE_0RC1LC_1RA0LG_0LD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_03 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LB1RC_0LE0LG_0LF0LB_0RB---_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_04 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1LE0LE_0LA1LF_1LG1LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_05 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LG0LD_1LA---_1RF0RE_1LA0RC_1LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_06 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LF_1RE1RC_0LA1RG_0RA0RE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_07 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LF_0LE0LC_1RF0RB_0RG0LG_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_08 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA1RC_1LE0LA_1LF0LG_1LC---_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_09 : ~halts (TM_from_str "1RB1LE_1RC1LE_1LD0RF_0LA1LA_1RC0LC_0RG1LC_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_10 : ~halts (TM_from_str "1RB1LE_1RC1LG_1RD0LF_0LA1RB_1LG1LF_---0LA_1LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_11 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_1RG0LE_1LB1LF_1LD---_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_12 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RF_1LE1LB_0LA0LC_0LA1RE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_13 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_0RD1LE_0RA0LF_1LG1LC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_14 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_0RE1LE_0RA0LF_0LG1LC_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_15 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA1RF_0RG1RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_16 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_0RB0LF_1RA0LG_---0LC_1RE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_17 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LF1LA_---1RE_1LC0RE_1LB1RA_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_18 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1RD1RE_1LC1RE_0LG1LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_19 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LE1LD_1LA0RF_1RD0LD_1RE0RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_20 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LB_0RE0LG_1LA1RB_0LE1LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_21 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0LG1LE_1LF1LC_0RA---_1RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_22 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA1RA_---0LE_1LF0RB_1RG1RG_0RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_23 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RE_0RB1LA_1LF1RG_1LA---_1RF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_24 : ~halts (TM_from_str "1RB0LE_1RC0LE_0RD0RF_1LA---_1LF1LB_1RA1RG_1RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_25 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1RD_1RA1RC_0RA1LF_---0LB_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_26 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1LE_0LA1LC_0RF0LG_1LC1RF_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_27 : ~halts (TM_from_str "1RB0RG_1LC---_1LF1RD_0RF1LE_1RG0LD_1RA1LC_1RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_28 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RC_1LE0LF_---1LA_0RG1LF_0LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_720_29 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RA_0LB1RB_0LF0LG_0LA0LB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
