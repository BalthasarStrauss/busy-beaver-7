(* RRBA7_784.v — 30 machine-checked BB(7) RRBA proofs (shard 784) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_784_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LB_1LA1LG_0RB1LA_1LE0LE_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_01 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RD0LB_0RB0RA_1LF1RD_1LG0RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_02 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA0RD_0LG0LE_0LF1LF_0RB1LE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_03 : ~halts (TM_from_str "1RB1RD_1RC0RB_0LA1LE_1LC---_1LF1RB_0LG0LD_0LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_04 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD0RD_1LE1RD_0RB1LA_0LE1LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_05 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RC_1LA1LF_0RB0LG_0RA0LD_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_06 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD1LA_1LE1RD_0RF1LC_1RF0RG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_07 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RD0LC_1RA1RG_1RF0RD_1LB---_1RF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_0LD0LC_1LA1LG_0RA0RA_1RC0LB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_09 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD0LE_1RE---_0LF1LC_0RF1RG_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_10 : ~halts (TM_from_str "1RB0LE_1LC0LB_0RD1LA_1LB0RE_0LF1LG_0RG0RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_11 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1LE_0LC1LA_1RF0LG_1LC0RF_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_12 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0RF_1LA0RC_0LA1LB_0RG---_1RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_13 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LA0LE_1LF0LD_0LG1RC_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_14 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0RA_1LE0RB_1LA1LD_1RG0LB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_15 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LA_1RE0LF_1LA0RB_0LE0LF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_16 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1LE1LA_1RB0LF_0LC1LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_17 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA1RF_0RG0LF_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_18 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RE_0LA1LB_---1RF_1RA0RA_0LG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_19 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RF_1LE1RD_1LF0LG_1LC0LE_0RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_20 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RD0RD_0RE---_1LD1LF_0RG1LA_1LF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_21 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1RE1LF_1RG0RA_0RG0RE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_22 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0RE1LE_0LE0LF_1LG1RA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_23 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LD1LA_1RE0LG_---1LF_1RD0LC_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_24 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RD1RC_1LE0RC_1LF---_0LB1LG_0LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_25 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RF_0RA0LE_0RD0LD_1LD---_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_26 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RA_0LB0LG_0LF0LD_0LA0RA_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_27 : ~halts (TM_from_str "1RB1LC_0LA1LF_0LD1LG_1LE0RF_1LA0LB_0RD1RF_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_28 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD1LA_1RE---_0RB1LE_1RG0LE_0RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_784_29 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RD_1LA0RA_0LF1RF_1RG0LD_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
