(* RRBA7_1958.v — 30 machine-checked BB(7) RRBA proofs (shard 1958) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1958_00 : ~halts (TM_from_str "1RB---_1LC0RC_1RF1RD_1RC0LE_0RA1LD_1LC0RG_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_01 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_0LC0LF_0RB1LB_0LG1RD_1RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_02 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LD_0RE1LA_1LB1RF_0RG---_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_03 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1LC_0RF1LE_1LA1LF_0LG0RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_04 : ~halts (TM_from_str "1RB0LD_0RC0LG_1RD1RC_1LE1LF_1LB1LD_0RB0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_05 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_0LF1LC_1RD---_1RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1RB_0RB1RA_1LG0LF_0RA0RB_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_07 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD---_1LA1RA_1LD1LF_0RG0LB_0RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_08 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1RB1LF_1RA0RA_0RE0LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LB_1RE1RA_1LA0RA_1LE0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_10 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD0RC_0LB0RB_0LA0LC_1LG1RA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_11 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD0LB_0LE1RC_---1LF_1RB1LG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_12 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_1LF0LG_0RE---_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_13 : ~halts (TM_from_str "1RB0RB_1RC1RE_0LD1LE_1RA1LC_1RF0LG_---0RC_0RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_14 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1LB_1RE0LC_1RF---_0RG0LG_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_15 : ~halts (TM_from_str "1RB0RD_1RC1LA_1LD1RA_0RC0LE_1RA0LF_0LG0LD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_16 : ~halts (TM_from_str "1RB0RE_1LC1LD_0RA1LA_1LB0LB_1RF1RG_---1LB_0RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_17 : ~halts (TM_from_str "1RB0RG_0RC1RC_1RD0LE_1LE1LC_1RG0LF_0LA1LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_18 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RE0LD_0LB1LD_0LA1RF_0LF1RA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_19 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RF_1RE---_1LA1RC_1RD0LG_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_20 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LD_1RB0RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_21 : ~halts (TM_from_str "1RB1LE_0LC0RE_0RA1LD_0LE---_1LF0RG_1LA0LB_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_22 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RC_1RG1LA_1LB0LD_0LC0RB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_23 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD1RG_1RE0LF_0RF0RB_1LB1LD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_24 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RD_1RA1RE_1RD1LA_---1RB_1LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_25 : ~halts (TM_from_str "1RB1LG_0LC0RF_0RB1LD_0LE0RC_1LC1LA_1LE1RA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_26 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RE0RD_1LE0RB_1LF0LC_0LA1LD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_27 : ~halts (TM_from_str "1RB1LG_1LC0LA_---0LD_1RE0RE_0RF1LB_1LE1RF_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_28 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1RB_1LE0LA_0LC1LF_1RF0RC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1958_29 : ~halts (TM_from_str "1RB1RA_1LC0LD_1LG1LD_1LE1LF_1RE0RA_0RE0LB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
