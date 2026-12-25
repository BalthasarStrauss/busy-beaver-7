(* RRBA7_274.v — 22 machine-checked BB(7) RRBA proofs (shard 274) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_274_00 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD1RF_1LE0LD_1LF0RC_1LB0RA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_01 : ~halts (TM_from_str "1RB1LD_1LC0RA_0RB1LC_0LE---_1LF1RA_0RC0LG_0LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_02 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LA1LD_0LB---_1LF0RF_1LG0LE_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_03 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LB1RC_1LG0LD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_04 : ~halts (TM_from_str "1RB0LB_0RC1RF_1LD1LA_1LE1LG_0RG1LF_1RA0LD_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_05 : ~halts (TM_from_str "1RB0LC_0LB1RC_1LD0RF_1LE0LD_0RC1LA_1RB1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_06 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD1RG_1LA0LF_0LD1RG_1LB0RA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_07 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RB_0LE0RG_1LG1LF_0LG1LB_0LA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_08 : ~halts (TM_from_str "1RB---_0RC0LC_0LD0RG_0LE1LF_1RA0LD_1LD1RC_1RF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_09 : ~halts (TM_from_str "1RB0LE_0LC0RA_0RD1LD_1RE---_1LF0RB_1LB0LG_0RE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_10 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RB_0RE0LE_0RA1LA_1RA0LD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_11 : ~halts (TM_from_str "1RB---_0LC1LF_1RD0RD_0RE1LG_1LB1RE_1RE0LD_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_12 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_0LE1LF_0RC---_0LG1LA_1RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_13 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RC_1LE1LA_1LG1RC_0RB0LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_14 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LB0LB_0LG1LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_15 : ~halts (TM_from_str "1RB1LE_0RC1RC_1LD1RD_0LA0RD_1LF1LC_0LG0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_16 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LF_1LE---_1RG0LF_1LG1LE_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_17 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RF0LD_0LE0LA_0RB0LB_---0RG_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_18 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD0RA_1RG0LE_1LB0LF_1RD---_1LA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_19 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_0LE1LA_1RA0RA_0RG1RE_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_20 : ~halts (TM_from_str "1RB1RE_1RC1RC_1LD0RG_0RF1LE_1RA0LD_1RF0RA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_274_21 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LF0RD_1LE0RB_1LA1LD_---0LE_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
