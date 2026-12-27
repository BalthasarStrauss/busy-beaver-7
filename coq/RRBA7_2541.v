(* RRBA7_2541.v — 30 machine-checked BB(7) RRBA proofs (shard 2541) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2541_00 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA1LD_1RE1RE_1LF0RB_1LB1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_01 : ~halts (TM_from_str "1RB0LF_1RC0RE_1RD1LF_1LB0RC_0RG1LD_0LC0LB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_02 : ~halts (TM_from_str "1RB0LG_1RC0LE_1RD1RA_1LB1RD_1LC0LF_0LA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_03 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LC0LD_1RC1LE_1LF1LA_1RB---_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_04 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LA_---1LC_1RA0RF_1RC1RE_0LB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_05 : ~halts (TM_from_str "1RB0RA_1RC---_1LD0RF_0LE1LE_1RC1LC_1RA0RG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_06 : ~halts (TM_from_str "1RB0RB_0RC0RA_0LD0LF_1LE0LG_1RB1LB_1LD0RC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_07 : ~halts (TM_from_str "1RB0RC_1RC0LA_1RD1RA_1LE1LF_1RC1LD_---0LG_0LC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_08 : ~halts (TM_from_str "1RB0RD_1LC1LC_1LD1LD_0RE1LG_---1RF_0RG1RA_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_09 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA0RB_1RF1LC_0LB0LA_---0RG_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_10 : ~halts (TM_from_str "1RB0RE_1RC1LG_1RD0LD_1LE0RB_1RA0LF_1LC0LC_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_11 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RA0LD_0LE1RC_1LB---_0RG0LG_1LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD0LD_1LE0RB_0LB1LB_0RG1LA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_13 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD1RA_0LF1LE_0RC0LF_0LB1LF_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_14 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RF1RE_0LF0RC_0LG0RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_15 : ~halts (TM_from_str "1RB1LB_1LC1RG_1LD0RA_0RE1LF_0RA1RE_---0LC_0LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_16 : ~halts (TM_from_str "1RB1LC_1RC1RA_0RD0RE_0LE1RG_1RF0LF_1LA1LF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_17 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RG0LE_0LF1LA_1LG---_1RD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_18 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RB0RD_1LE0RE_1LC0LG_1RD1RC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_19 : ~halts (TM_from_str "1RB1LF_1RC0LC_1LD0RA_1RG0LE_1LB1LF_1LC---_1LD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_20 : ~halts (TM_from_str "1RB1RD_0RC1RA_1LD0LE_1LE0RF_1LA1LC_0RG1RE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_21 : ~halts (TM_from_str "1RB1RE_0RC1LD_1RD0RF_1LA1LB_1RA0LB_---1RG_0RE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_22 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RE0RA_1RF0RA_0RA0RG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_23 : ~halts (TM_from_str "1RB1RF_0LC1RE_1RA0LD_1LE1LG_0RF---_1LC1RC_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_24 : ~halts (TM_from_str "1RB---_0LC1RE_1LC0LD_1LE1RB_0RF0RG_0RC1RF_0LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_25 : ~halts (TM_from_str "1RB---_1LC1LD_1RD0LC_1LB0RE_0RF1RD_0LF1LG_0LG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_26 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1RD_1LF0RC_1LE0LF_1LG1LD_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_27 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_28 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LD1LD_1RE1LA_1RB1LA_0RG1LB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2541_29 : ~halts (TM_from_str "1RB0LB_1LC0RF_0LD1LD_1RE1LA_1RB1RC_0RG1LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
