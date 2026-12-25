(* RRBA7_132.v — 30 machine-checked BB(7) RRBA proofs (shard 132) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_132_00 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RE1LD_1RA0LC_1RE0RA_0RG0RD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_01 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RA_1RA0LE_0RB1LD_1LF1RG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RA0LE_0RF1LD_1RF0RA_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_03 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LA---_0RB1LE_0LD0LF_0RA1LG_1RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_04 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD1RF_0RC1LE_1RA0LD_1RG0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_05 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RF1LD_1RE1LF_1RA0LB_0LG0RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_06 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_07 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD0RA_1LE---_0RB1LF_1RA0LE_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LF_0LB0RA_1LA1LC_1LD0RE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_09 : ~halts (TM_from_str "1RB0LE_0RC0RD_1RD1RF_1LA0RG_0LF0RB_0RA0LD_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_10 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD1LE_1LB1RD_0LA---_0RB0LD_0LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_11 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RE0LD_1LA0LG_0RD1RB_0LC0RB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1RA1LA_1RC1RG_1LB1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE0LD_1RA1LA_1RB1RG_0RC0LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_14 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RA0LD_0RE1LE_0RB0LF_---1LA_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_15 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LD0LC_1LE1LG_1RA1LA_0LA1LE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_16 : ~halts (TM_from_str "1RB0RA_1LC0RF_1LG1RD_1RB0LE_1LA0LF_0RB1LD_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_17 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0RB_0LE0LD_1LA0LA_1RG0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_18 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LE1LD_1LC1RE_0LF1LA_0RA1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_19 : ~halts (TM_from_str "1RB0RD_1RC1LG_1LC0LA_0RE1LE_---1RF_1LB1RF_1LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_20 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_---0LG_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_21 : ~halts (TM_from_str "1RB0RE_1RC1LC_1LD0RA_1LB0LD_0RB1RF_0RG0RE_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_22 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD1LC_1RA0LE_---1LA_1RB0LG_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_23 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RA_0LB1RB_0LF0LG_0LA0LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_24 : ~halts (TM_from_str "1RB1LB_1LA0RC_---0RD_1LE1RD_0LA1LF_1LG0LE_1RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_25 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG0LD_1LA1LF_1RD0RE_---1RE_0LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_26 : ~halts (TM_from_str "1RB1LD_0RC0RE_0LD0LF_1LA1RB_0RF1RB_1LC1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_27 : ~halts (TM_from_str "1RB1LD_1LC0LF_1RC0RD_---0RE_1LF1RE_1LG1LB_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_28 : ~halts (TM_from_str "1RB1LD_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1LE1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_132_29 : ~halts (TM_from_str "1RB1LD_1RC0LD_1LB0RG_0LF0RE_1RF0RD_1RA0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
