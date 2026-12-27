(* RRBA7_2396.v — 30 machine-checked BB(7) RRBA proofs (shard 2396) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2396_00 : ~halts (TM_from_str "1RB1RD_0LC1LC_0RF1LD_1RE0LB_0RB1RA_1RG0LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RG0LD_1RE1LB_1RA0LC_---0LB_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_02 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD---_1RA0LE_0RF1LD_1LE1RG_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_03 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RD_1RE0LF_1RA1RC_0LG0LE_0LD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_04 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LD0RB_0LE0LB_0RF1LC_1RA0LA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LD_1RB1LB_1RA0RF_0LB0LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_06 : ~halts (TM_from_str "1RB1RG_0RC0LG_1RD1RF_1LE0RB_1RG0LF_1LG---_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_07 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB0RF_0LA0LE_1LC1LE_---0RA_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_08 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0LD_0RE1RF_1LA0LG_1LG0RB_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_09 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1LE1RF_0LF0LF_1RC0LG_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_10 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0RD_0RB1LB_1RF0LF_1RA1LG_0LC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_11 : ~halts (TM_from_str "1RB0LC_0RC1RD_1RD1LE_1LA1RA_0RF1LA_---1RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_12 : ~halts (TM_from_str "1RB0LC_0RC1RD_1RD1LE_1LA1RA_0RF1LA_---1RG_0RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_13 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LD_0RE1LA_1LB1RF_0RG---_1RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LB_1RC0LG_0LF1RB_1LA1RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_15 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1LG_1LF1LE_1LD0RB_0LC1LA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_16 : ~halts (TM_from_str "1RB0LE_1RC0LE_1RD0RF_0LE---_1LG1LB_1RA1RG_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_17 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LC1RD_1LE1RG_0RF1LA_1RF0RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_18 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RG_1RF1LA_0RD1RC_---0RB_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_19 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_1LE0RF_0RC1LA_1LE---_1LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_20 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE1LD_1LE0RC_1LF1RC_1LA1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_21 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD1RA_1LE---_0RG0LA_1LB1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_22 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RA_1LE0RG_0RG0LA_---1LE_1RD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_23 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0RA_0LF1LE_---0LF_1LC1LG_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_24 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1RC_0RG1LE_1RF0LD_1RG1RE_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_25 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_0LE0LF_1LA0LB_1RB0RG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_26 : ~halts (TM_from_str "1RB1LC_0LA0RD_1RD0LF_1RE1RC_0LA1RG_0RA1RE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_27 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1RB_1LE---_1LF0RC_1LG0RB_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_28 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD1RE_0LE0RE_1LF0LF_1RG1LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2396_29 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LD0RF_1RF0LE_0RB1LD_1RB1RD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
