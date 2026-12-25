(* RRBA7_879.v — 30 machine-checked BB(7) RRBA proofs (shard 879) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_879_00 : ~halts (TM_from_str "1RB0RG_1RC1LE_1RD1RF_1LB0LB_1RF1LF_1LD0RA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_01 : ~halts (TM_from_str "1RB0RG_1RC1RA_0RD1RG_0RE---_1LF0LC_1LA0RB_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_02 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RF1RE_1LF0RC_---0RG_0RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_03 : ~halts (TM_from_str "1RB1LC_1LA1RD_0RB0RF_1RB1RE_1RC---_1RG0LB_0RF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_04 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RC_1LG1LE_0RB0LA_1RD0RC_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_05 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD1RE_1LC1LA_1RF1LE_---0RB_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_06 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD1LB_1RC0LG_0LA0LF_0LC0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_07 : ~halts (TM_from_str "1RB1LG_0RC1LB_1RD1RF_1LE0LB_0LF0LA_1RC0LB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1RE1LG_1LF1RF_0LG0RE_1LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_09 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_0RF1LE_0LB0LF_1LB0LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_10 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1RF_0RF1LE_1LE0LF_1LB0LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_11 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA1RF_0RG0LA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_12 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD1LE_1RA0LE_0RA1LD_1LB1RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_13 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD1LB_0RA0LF_0LG0LD_1RA0LC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_14 : ~halts (TM_from_str "1RB1RE_1LC1RE_---1LD_1RE1LG_1RA0LF_0RE1LF_0LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_15 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RE0LD_0RE1LG_0RA---_1RB0LE_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_16 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_17 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0RA_1LE0RF_0LG0LF_1LC0LE_1RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_18 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1LF_1LG1RE_---0LF_1LC1RD_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_19 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RD0RD_0RE1LA_1LD1RE_1LG1LD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_20 : ~halts (TM_from_str "1RB0LB_1LC0LG_---0LD_1RE1LB_1RF1LB_1RB1RD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_21 : ~halts (TM_from_str "1RB0LC_0RC1RD_1RD1LE_1LA1RA_0RF1LA_1RG0LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_22 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB1RF_0RE1LB_1RF---_0RG1RG_0LA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_23 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RG_1LA1RA_1LD1LF_0RC0LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_24 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RC1LA_1RA0LC_0LF1LF_0RD1LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_25 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1LE---_0RA1RA_1LE1LG_0RC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_26 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD1RA_0LA1RE_0RG0RC_1RC0LE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_27 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1RE0LC_1RF1RD_1RA0RG_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_28 : ~halts (TM_from_str "1RB0RG_1LC1RE_0RF1LD_1RE0LC_1RF1RD_1RA1RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_879_29 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_1LA1RE_0LF1RB_0RD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
