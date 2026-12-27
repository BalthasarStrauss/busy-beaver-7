(* RRBA7_2387.v — 30 machine-checked BB(7) RRBA proofs (shard 2387) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2387_00 : ~halts (TM_from_str "1RB1RA_1RC0LD_0LD1LG_---1LE_1RE0LF_0LE0RA_1LF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_01 : ~halts (TM_from_str "1RB1RD_1LB0LC_0LD1LC_0LE1LE_0RF0RG_1RE0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_02 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LC_0RD0RA_0LG0RF_---1RG_0LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_03 : ~halts (TM_from_str "1RB1RF_0RC1RG_0RD---_1LE0LB_1LF0RA_1RA0RG_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_04 : ~halts (TM_from_str "1RB1RG_0LC1RE_---1LD_0LE1LF_0RF0RA_0LG0LB_1RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_05 : ~halts (TM_from_str "1RB---_1LC0LG_1RF0LD_1RE0RA_0LF0RF_0RD0LB_1RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_06 : ~halts (TM_from_str "1RB---_1LC1RD_1RD1LB_0RG0RE_0RF1RD_1LG1RA_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_07 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LE0LE_0LF0RF_0RG0LB_0LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_08 : ~halts (TM_from_str "1RB---_1LC1RG_0RD0LD_0LE1LF_1RA1RC_0RE1LG_0RC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_09 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1RG_1RE0LF_1LD0RB_1LC1LD_0LD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_10 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RD_0RG0LE_0LF1LF_0LC0RF_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF0LD_1LA0LA_1RA1RC_0RG0RC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_12 : ~halts (TM_from_str "1RB0LC_0RC1RC_0LD1LD_1RE1RG_1LF1LA_---1LE_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_13 : ~halts (TM_from_str "1RB0LC_1RC---_1RD0LD_0LE0RG_1RA1LF_1LC1LA_0RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LC0LD_0LA1RA_0RB0LF_---1LG_0LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_15 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RG_1LE---_0LF0LE_1LB1LA_1RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_16 : ~halts (TM_from_str "1RB0LD_0RC1RC_1RD1RA_0LE0LF_1LG1LA_0RA1RE_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_17 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RE1LD_1RE0LC_1RA0RA_---0LG_0RD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RG_1RA0LE_0RB0LF_0RD0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_19 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RF1LB_1LF0LG_1RC0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_20 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1LF_1RE0RB_0RF---_1LC0LG_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_21 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LD0LB_1LA0RA_1RD0RG_1LD1RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_22 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_---1LC_1RA0RB_0LG1LB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_23 : ~halts (TM_from_str "1RB0LG_1RC1RF_0LD1LA_---1RE_1LE1LC_1RA0RB_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_24 : ~halts (TM_from_str "1RB0RC_1LA---_0LG1RD_0RE0LC_1RF1RA_1LD0RD_1RE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_25 : ~halts (TM_from_str "1RB0RD_0RC0RE_0RD0LE_1LD1RC_0LG0LF_1LA---_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_26 : ~halts (TM_from_str "1RB0RD_1LC0LE_0LD1LB_1RE1LF_0RA0RC_1RG0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_27 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1LB_1RE0LC_1RF---_0RG0LG_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_28 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1LB_1RE1LF_0RA0RC_1RG0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2387_29 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RE_0RG1LE_1RA1LB_---0LC_0RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
