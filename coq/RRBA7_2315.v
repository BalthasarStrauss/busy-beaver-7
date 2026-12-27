(* RRBA7_2315.v — 30 machine-checked BB(7) RRBA proofs (shard 2315) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2315_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RB1LD_1LC0LC_1LC0RA_1RA0LG_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_01 : ~halts (TM_from_str "1RB0LB_0RC1LG_0LD0RD_1RE0LB_1LF0RB_0LA0LE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_02 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD1RE_1LC1RG_1RC0LF_0RA1LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_03 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD1RG_1LA1RA_0LA1LF_0RC0LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_04 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LB_0RE---_1LA1RA_1RF1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_05 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RA_0LE1LE_1RC1LC_0LC0LG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_06 : ~halts (TM_from_str "1RB1LB_1LA0RC_0RE1LD_1LE---_1LG0RF_1RG0LB_1RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_07 : ~halts (TM_from_str "1RB1LD_1LC---_1LD0LC_1RE0RF_0LB1RF_1RA1RG_1LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_08 : ~halts (TM_from_str "1RB1RD_0LC1LC_0RF1LD_1RE0LB_0RB1RA_1RG1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_09 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA0RF_1RG0LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_10 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LD1LD_1RD0RE_1RA0LF_1RG---_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_11 : ~halts (TM_from_str "1RB1RF_1RC1RD_0LD---_1LB1LE_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_12 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RE_1LF1LC_0LG0LF_0RB1LA_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_13 : ~halts (TM_from_str "1RB0LC_1LA0LF_1LD0RA_0LE1LA_1RC0RG_---1LG_1RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LE_0RB0LG_1LC0RF_0LB1LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_15 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RG_1RG1RE_0LF---_1LC1LB_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_16 : ~halts (TM_from_str "1RB0LD_1RC1RE_0RD0RG_1LE0LF_1LA1RA_0RB0RD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_17 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RC_1RA1LG_0RF1LA_1RF0RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_18 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LD_1LE1RF_0LC1RA_0RG---_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_19 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0LD_0LE0LF_1RA1LA_1LD0RA_0RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_20 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD1RA_1LE---_0RG0LA_0LG1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_21 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1LA_1RE1RG_1LA1RA_1LA1LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_22 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_0RB1RE_0RC1LF_0RD0LG_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_23 : ~halts (TM_from_str "1RB0RD_0RC---_0LD1LC_1LE0RE_0RF0LC_0LG1RG_1RD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_24 : ~halts (TM_from_str "1RB0RD_1LC1LD_1RA1LB_0LA0RE_---1RF_0LG0RD_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_25 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD0RA_1LE1LB_0LA1LG_0LD0LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_26 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_0LF1RE_0LF0LB_1RA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_27 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RE_1LB0RC_0RD1RF_0LB1RG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_28 : ~halts (TM_from_str "1RB1LC_1LA0RF_0RD---_0RG1RE_1LB0LB_1RD1LG_1LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2315_29 : ~halts (TM_from_str "1RB1LD_0LC0RE_---0LD_1RE0RA_1LF1RC_1LG0LG_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
