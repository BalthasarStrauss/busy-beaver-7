(* RRBA7_876.v — 30 machine-checked BB(7) RRBA proofs (shard 876) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_876_00 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1LC_1LE0LD_0RE0RA_0LD0RB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_01 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RA0LD_1RA1LE_0LB0LF_0RC0LC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_02 : ~halts (TM_from_str "1RB---_1LC1RF_0RD0LD_1LE1LF_0RB1LA_1LD0RG_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_03 : ~halts (TM_from_str "1RB0LB_0RC1LE_0RD0LG_1RE1LB_1LF1RE_---1LC_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_04 : ~halts (TM_from_str "1RB0LB_0RC1LF_0RD1LA_1LE1RE_0RF0LC_1LG1RF_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_05 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF0LD_1LA1LB_1RA1RG_1LD0RC_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_06 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RA1LD_0LE1LG_0LF---_1RG0RC_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_07 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD1LG_1RE0RD_1LB1RF_0LC0LD_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_08 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LF1LD_1LE1LG_1LF---_1RG0RG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_09 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LD0RF_0RG1LE_1LB1LF_1RC0LA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_10 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RC_1LE1LF_1RC1RC_0LG1LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_11 : ~halts (TM_from_str "1RB0LD_0RC1LF_1RD1RA_0LE0LF_---1LA_0RA1RG_1LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_12 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LG0LE_0RA0RF_1LG---_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_13 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RF1LA_1LE0LD_0LC0RF_0RB0RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1RD0LE_1LE1RA_1RA0LF_0RF1LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_15 : ~halts (TM_from_str "1RB0LE_0LC0RF_1RA0LD_1LE1LA_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_16 : ~halts (TM_from_str "1RB0LE_1LC0RA_0LG1RD_0RB1RE_1LA0LF_0LG---_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_17 : ~halts (TM_from_str "1RB0LF_0RC0LG_1RD1RC_1LE---_1LB1LF_1LE1LG_0RB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_18 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD---_1RE1RG_1LA0LG_0LB0RC_0RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_19 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD1RA_1LE1LC_0RG0LA_---1LE_1RD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_20 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LG0LD_0RA1LE_---0LF_1RA1LA_0RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_21 : ~halts (TM_from_str "1RB0RA_1RC0LA_1LD0RB_1LE0LD_0RA0LF_0LG1LB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_22 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RC_0LA1LC_0LG1LE_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_23 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LA0LD_1LC1LG_1LF1RE_---1LC_0RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_24 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RC_1RE1LE_0LA0LF_0LG1LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_25 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD0RB_1LE0LD_1RB0LG_0RA---_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_26 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD0LF_1LE0RD_1LG1LC_---1RD_0LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_27 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE1LD_0LE0RE_1LF0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_28 : ~halts (TM_from_str "1RB1LB_1LC1RG_1RA1LD_0LE1LC_1RF---_0RG1LF_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_876_29 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LF_---1RE_0RG1RC_1RF0LE_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
