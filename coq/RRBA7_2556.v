(* RRBA7_2556.v — 30 machine-checked BB(7) RRBA proofs (shard 2556) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2556_00 : ~halts (TM_from_str "1RB1RD_0LC1LC_0RF1LD_1RE0LB_1RC1RA_1LA1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_01 : ~halts (TM_from_str "1RB1RD_0LC1RG_0RF1LD_1RA0RE_0LB1LB_1RF0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_02 : ~halts (TM_from_str "1RB1RD_0LC1RG_1RF1LD_1RA0LE_0RC1RB_0RA0LD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_03 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0LD_1RE0LF_1RA0LC_0LF1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_04 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0LD_1RE0LF_1RA0LC_1LA1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RF0LD_1RE1LF_1RA1LF_---0RG_1LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_06 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA0RF_0RG0LF_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA0RF_1RG0LB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_08 : ~halts (TM_from_str "1RB1RD_1LC1RE_0RE1LD_1RA0LC_0RF1RG_---1LB_1RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_09 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1LB1RE_0LC1LC_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_10 : ~halts (TM_from_str "1RB1RD_1RC0RC_0RD1RG_1LD0LE_1RB1LF_0LB1LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_11 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LD0RF_1RA0LE_0RA1LD_1LC1RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_12 : ~halts (TM_from_str "1RB1RE_0LC---_1LC0LD_1LE1RB_0RF0RG_0RC1RF_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_13 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LD---_0RA1LF_0LD1RA_1RG0LD_1LE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_14 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA1LG_0RE---_1LF1RF_1RA0LC_0RB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_15 : ~halts (TM_from_str "1RB1RE_0RC1RF_0LD1RG_1LA1LE_1RA1LB_1LD0LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_16 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RG1LD_0RF1LE_1RA0LD_1RF0RA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_17 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_1LE0RA_1LF0RA_1RD1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_18 : ~halts (TM_from_str "1RB1RE_1LC1LE_1LG1LD_1RA---_1LB0RF_0LC1RE_0RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_19 : ~halts (TM_from_str "1RB1RF_0LC---_1RA0LD_1RC1LE_0RG1LC_1RD1RC_0RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_20 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LG_1LE---_1RA0LC_1LE1RE_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_21 : ~halts (TM_from_str "1RB1RF_0RC1RC_1LD0LD_0RE1LF_1RG0LC_1RA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_22 : ~halts (TM_from_str "1RB1RF_0RC1RD_1RD---_1LE0RA_0LG1LF_1RA0LE_0LF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_23 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD1RG_0RE1LF_1RE1RC_1RA0LD_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_24 : ~halts (TM_from_str "1RB1RF_1LC---_1RF1RD_0RC1LE_0RC0LF_1RG0LD_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_25 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RC0RG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_26 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LF1RA_1RG0RB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_27 : ~halts (TM_from_str "1RB1RF_1LC1LG_1LE0LD_1LB1LF_0RA---_1LD0RA_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_28 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0RA_1LF0LE_0RB1LF_1RA0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2556_29 : ~halts (TM_from_str "1RB1RG_0LC1RA_---1LD_1LE1LB_1RF0LB_0RA0RB_0RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
