(* RRBA7_969.v — 30 machine-checked BB(7) RRBA proofs (shard 969) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_969_00 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RD1LB_0RA1LD_0LB1RF_0RC1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_01 : ~halts (TM_from_str "1RB0RF_0LC0LG_0RA1LD_0LE0LB_0LF0RF_1RC1LC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_02 : ~halts (TM_from_str "1RB0RF_1LC0LD_1RE0RD_1LG1LB_---0RA_1LD1RF_1RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_03 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LB1LC_1LE0RC_0LF0LA_1LG---_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_04 : ~halts (TM_from_str "1RB1LB_0RC1LD_1RD0LD_0LE1RC_1LG0LF_0RE0RA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_05 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0LE_1LE1RC_0LG1LA_---0LE_1RB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_06 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LF_1RA0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_07 : ~halts (TM_from_str "1RB1LC_1LA1LC_1LD0RE_1RC0LF_1LB1RC_0LG---_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_08 : ~halts (TM_from_str "1RB1LC_1RC0LG_1LD1RF_0RD1LE_1RF0LB_1RA1RC_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_09 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA1RB_0LF1LE_0LD0LA_1RF0RG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_10 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD1RB_0RE0LA_1RC0LF_0RD0LD_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_11 : ~halts (TM_from_str "1RB1LF_1LC---_1LD0RC_1RE0LA_0LF1RC_1LB0LG_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_12 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC1LE_1RE0RF_1RD0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_13 : ~halts (TM_from_str "1RB1LF_1LC1RB_0RE0LD_0RD1RE_1LA0RF_1LG0LC_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_14 : ~halts (TM_from_str "1RB1LG_1RC0RF_0LD---_0RA1LE_1RF0LD_1RG1RE_1LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LE1LD_1LB1LF_0RB---_1LG0LG_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_16 : ~halts (TM_from_str "1RB1RC_1RC---_1RD1RG_1LE1RA_0LG1RF_1LD0RF_1LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_17 : ~halts (TM_from_str "1RB1RD_1LC0LF_---0LD_1RE1LB_1RA0LA_0RG1RF_1RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_18 : ~halts (TM_from_str "1RB1RE_1RC---_0LD0RF_1LD0LA_0RC0LE_0RG1RA_0RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_19 : ~halts (TM_from_str "1RB1RG_0RC1LB_1LC1RD_1RA0LE_---1LF_0RB1LD_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_20 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0LA_1LE0RE_0RF0LB_0RG1RG_1RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_21 : ~halts (TM_from_str "1RB---_1LC0RE_0LB1LD_1RD1RE_0RB1RF_1LG0RA_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_22 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD1LG_1LF0RE_---1RF_1LB0RA_1LC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_23 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD0LF_1LE1RG_1LA1RA_0RB0RD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_24 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LC1RD_0RG1LE_0RF1LA_1RF0RB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_25 : ~halts (TM_from_str "1RB0RB_0RC---_1LB1LD_0RE1LF_1LD1RE_1LG0LG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_26 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_0LG0LF_0RF0LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_27 : ~halts (TM_from_str "1RB0RC_0RC0RD_1LD1LE_1RE0RB_1LG0LF_---1LC_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_28 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LE1LD_0LB0LA_1RA1LA_0RG1LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_969_29 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1LA_0LC1RE_1RF0RB_0RC---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
