(* RRBA7_785.v — 30 machine-checked BB(7) RRBA proofs (shard 785) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_785_00 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LF1LD_1LE0LC_0RB0RA_1RF0RE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_01 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD0RE_0RA1LE_0LG0LF_0RC0LB_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_02 : ~halts (TM_from_str "1RB1RG_0LC1LF_0LE1LD_0LB---_1RE1LF_0RF0RA_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_03 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_0LD1LB_1RA1RG_1LC1RD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_04 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RF1LB_1LF1LG_1RC0LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_05 : ~halts (TM_from_str "1RB0LF_1LC1RC_0RE1LD_0LB1RE_0LA1RD_---1LG_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_06 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1RB0LB_0LG1LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_07 : ~halts (TM_from_str "1RB0RF_0RC1RG_0LD1LD_1RE1LE_1LC0RA_0LE0LA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_08 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1LG_1LE1RD_1LB1LF_0LA0LC_0RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_09 : ~halts (TM_from_str "1RB1LC_0LA0RF_1LD0LD_0LE0RB_1RC1LG_1LA1RF_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_10 : ~halts (TM_from_str "1RB1LE_0LC0RD_0RC1LA_1RE0RE_1LF1LC_1LF0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_11 : ~halts (TM_from_str "1RB1LE_0RC1LC_0LD0RD_1LA1RD_0LF1LG_1RG---_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_12 : ~halts (TM_from_str "1RB1LG_0LC0RF_0RB1LD_1RC0LE_1LC1LA_1LE1RA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_13 : ~halts (TM_from_str "1RB1RD_0LC0RG_1LD0RB_1RA0LE_0RF1RB_1RF0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_14 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LF0LD_1RE1RB_1RD---_0LG0RD_1LG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_15 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0LA_1LE0RE_0RF1LF_0RG1RG_1RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_16 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LB1LD_0LA0RF_0LG1RG_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_17 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_0LB0LA_1RA1LG_0RG1LB_1RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_18 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RB0LD_0RE1LF_1RC---_0RB0LG_1LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_19 : ~halts (TM_from_str "1RB0LC_1RC1RB_1RD0LE_1LE1RA_---1LF_0RG1LA_0RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_20 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0RE1RG_0LE0LF_1LD1RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_21 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LE1LD_1RE0LG_---0LB_1RA1RF_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_22 : ~halts (TM_from_str "1RB0LE_0RC1RA_0LD0RA_1LE0LA_0RG0LF_1LA1LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_23 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1RD_0RC---_1LF0RB_1LG1LE_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_24 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA1LG_0RD1RB_0LC0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_25 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RG_1RG0RE_---1LA_1LC1LB_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_26 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LF_0LC0LB_0RF0RG_0RC0LD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_27 : ~halts (TM_from_str "1RB1RE_0RC0LG_1RD---_0LA0LB_1RF0LD_1LB1RD_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_28 : ~halts (TM_from_str "1RB---_0RC1LD_1LB1RC_0LE0LF_0LG0LA_0RB1LD_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_785_29 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD0LG_1LE1RG_1LA1RA_---1LC_0RE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
