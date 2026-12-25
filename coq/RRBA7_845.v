(* RRBA7_845.v — 30 machine-checked BB(7) RRBA proofs (shard 845) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_845_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1LA1LE_1LF1LC_0RG0LC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_01 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1RG_1LE0LG_0RF1LA_1LG1RF_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_02 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LE_1RA0LF_0LG0LD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RC1LD_1LA---_0RB1RB_1RG0LE_0LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_04 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD1LF_1LA0RA_1RF1RC_1LD0RC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_05 : ~halts (TM_from_str "1RB---_1LC0RD_1LE1RB_0LC0RB_0LF0LA_1LB0LG_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_06 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1LF_0LE0LD_0RF0LC_0RG0RG_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_07 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LG_0LE1LC_0RB0RF_0RA1LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_08 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RG_1LA0LF_0LD0LD_1LB0RA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_09 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LE0RD_0LF1LA_0LC0LD_1RA1LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_10 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE1LF_1RF0RE_1LG1RE_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_11 : ~halts (TM_from_str "1RB0LD_1RC1LD_1LB1RA_0RE0LE_1LF0RG_1RF0LB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_12 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LE1RD_0RB---_0RA0LF_1LA1LE_0LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_13 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB0RB_0LF0RE_1RF0RG_1RA0LA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_14 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RA1LD_1RE0LF_0RF1RA_0RA1LC_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_15 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RE0RA_1LE0RC_---0LF_1LA1LF_0LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_16 : ~halts (TM_from_str "1RB---_1LC1RB_0LF1LD_0RE1LE_0LB0LC_1RG0RF_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_17 : ~halts (TM_from_str "1RB0LB_0LC0RD_---1LD_1LE1RF_1RD1LF_0RA1LG_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_18 : ~halts (TM_from_str "1RB0LF_1LC0LD_0LD0LC_1LE0LB_1RF1LF_1RA0RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_19 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RE0LD_1LB0RB_0RA1RC_0LG1RA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_20 : ~halts (TM_from_str "1RB1RA_1LC1RA_0RG0LD_0LE1LF_1LF---_1LB0LC_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_21 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LB1LD_0RA1LE_1LF0LF_0LD0RD_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_22 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LF1LD_1RA0RA_1LB1RC_1LD1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_23 : ~halts (TM_from_str "1RB0LC_1LB1RA_0RA1LD_0LE1LG_0RF---_1RC0RC_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_24 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RG_1LE1LE_0RA0LB_1LC0RF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_25 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA0LG_1RA1RE_0LB0RA_0LC---_1LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_26 : ~halts (TM_from_str "1RB1RG_0LC0RB_1LF1RD_1LE1LG_1LA0LD_0LA---_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_27 : ~halts (TM_from_str "1RB0RC_1RC0LG_1RD1RB_1LE1LD_1RA1LF_---0LA_0RC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_28 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_1LE0RA_1LF0RA_0LG1RC_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_845_29 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD1LF_1RE---_0LC0RB_1LG1RF_0RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
