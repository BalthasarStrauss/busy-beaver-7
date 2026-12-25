(* RRBA7_758.v — 30 machine-checked BB(7) RRBA proofs (shard 758) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_758_00 : ~halts (TM_from_str "1RB1LC_1LC1RA_0LG0LD_1LE1LF_1LA---_0RF0RA_1RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_01 : ~halts (TM_from_str "1RB1LD_1RC1LC_1LA1RE_0LG0RB_1RB0LF_0RE1LF_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_02 : ~halts (TM_from_str "1RB1LE_0LC0RE_1LD0RB_0LE---_1LF0RG_1LA0LC_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LB_1RG0RE_0LA0RF_0LC1RE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_04 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0LB_0RE1LC_0RE0RA_1RE---_1LF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_05 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LA0LE_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_06 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD---_1RD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_07 : ~halts (TM_from_str "1RB1RA_1LC---_1LB1LD_1LE1LF_1RE0RA_0RE0LG_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0RE---_0LE0LF_1LF1RG_1RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_09 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RE0LD_0RA1LE_1RD0LF_1RA0LC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_10 : ~halts (TM_from_str "1RB---_0RC1LE_0RD1RC_1LA0RF_1LD0LB_1LF0LG_1RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_11 : ~halts (TM_from_str "1RB---_1LC1RG_0RB0LD_1LE1LG_0RF1LA_0LB1LC_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_12 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RE_0LF0LE_1LB0LD_1RE1RA_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_13 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_0RC1LF_1LG0LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_14 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1RF_1LD1RE_0RC1LA_1RG---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_15 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1RD_1RE0LF_0RF1RC_1RC1LG_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_16 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_0LB1RC_0RE1LF_0LG1LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_17 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD0RB_0RA1LE_1LG1LB_1RB0LC_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_18 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RA_0LB0RF_0LF1LG_0LA0LB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_19 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD0RE_0LE1RG_1LF0LF_1LA1RA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_20 : ~halts (TM_from_str "1RB1RF_0RC1RE_0LD1RG_0LB1LF_1LD0LD_1RA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_21 : ~halts (TM_from_str "1RB---_1LC1LG_0LF0RD_1LE1RD_0LA1LB_1LE0RC_1RF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_22 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF1LD_1LE1LA_0LB0RG_0RG---_1LC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_23 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LB0LE_0LA1LF_1LG1LB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_24 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1RE0LC_1RF1RD_1RA0RG_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_25 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_1LE1LG_0RA1RB_0LE0RA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_26 : ~halts (TM_from_str "1RB1LB_1LA1RC_1LD0RC_1LE1LG_1LF0RB_0LD1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_27 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LD0LD_1LE0LE_1LF0RA_1RE1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_28 : ~halts (TM_from_str "1RB1LD_0RC1RA_1LD1RF_0LE0LB_1LA0LC_1LG0RC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_758_29 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_0LE---_0LG0LF_0LC1LA_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
