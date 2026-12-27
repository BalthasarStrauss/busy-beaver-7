(* RRBA7_2314.v — 30 machine-checked BB(7) RRBA proofs (shard 2314) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2314_00 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RA_0RB0LD_0LF0RF_1LG1RF_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0RF_1RA0LG_---1RE_1LF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_02 : ~halts (TM_from_str "1RB0RC_1RC1RB_1LD0RF_0LE1LE_1LA1LD_0LD1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LC0LD_1RB0LE_0RD1RF_1LG1LD_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_04 : ~halts (TM_from_str "1RB0LE_1LC1LA_0RD0LB_---1LE_1RF1LG_0RA0RF_0LG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_05 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LD1RG_0LE---_1LA0LC_1RF1LE_0RB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_06 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1RA_1LA1RG_0LA0RB_0RC1LE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_07 : ~halts (TM_from_str "1RB1RA_1LC1LB_0RA0LD_0RC1LE_0LF0LG_1RA---_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_08 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0LD_1RE0LF_1RA0RF_0LE1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LF_1LB0RC_1RG1LD_0LC0LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_10 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0LA_1LB0RE_0LC1RE_1RG1LF_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_11 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LC0LD_1RC1LE_1LF1LA_1RB---_0RF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_12 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LG1LD_1LE0LA_0RB1RA_1RA0LE_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF1LD_0LE1LA_1RE0RD_0RA0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_14 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LG1LA_0RF1RE_0LF0RC_0LA1LF_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_15 : ~halts (TM_from_str "1RB---_0LC0RF_1RC0RD_1LE1RG_0LB0RG_0LF1LE_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_16 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RC_0LB0RA_1LB1LF_1RF0LG_1LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_17 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LB1LD_0LA1RF_1RB0RG_0RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_18 : ~halts (TM_from_str "1RB---_1LC0RE_0LA1LD_1RB1LB_0RB1RF_0LG0RC_0LD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_19 : ~halts (TM_from_str "1RB---_1LC0RE_0RF1RD_1RA1RE_0RB0RC_1LG0LF_1LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_20 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE0LA_1LA1RA_0RC1LG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_21 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD---_0RE1LE_1LG1RA_0LG1LF_1LD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_22 : ~halts (TM_from_str "1RB0RA_0LC0LE_0LD1LC_1RD0RA_1RC1LF_1LG---_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_23 : ~halts (TM_from_str "1RB0RA_0LC0LG_0LD1LC_1RD0LE_---1RF_0RA1LB_1LF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_24 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG1RE_0LE0LF_0RB1RA_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_25 : ~halts (TM_from_str "1RB1LB_1RC1LF_1LD0RB_0RC1LE_0LG0LD_0RG0LC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_26 : ~halts (TM_from_str "1RB1RD_0RC0LE_1LD1LF_1LB0RA_1LC1LG_1RD0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_27 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RF_1LB0RA_1LC1LF_1LE0LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_28 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD0RE_1RF0LE_1LF1LD_1LG0RB_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2314_29 : ~halts (TM_from_str "1RB1RE_0RC---_1LD0LG_1RA0RF_1RF1RD_1LC0LE_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
