(* RRBA7_418.v — 17 machine-checked BB(7) RRBA proofs (shard 418) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_418_00 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RD_0LA0RG_0LF0RB_0RC1LE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_01 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_1LF0LB_0RG---_1RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_02 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_0LB0LG_1RF0RC_1LC0RG_1RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_03 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0RA_0LE---_0RE0LF_1LB0RD_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LF1LD_1RB0LG_0RB1LD_1LD---_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_05 : ~halts (TM_from_str "1RB1LC_1LA0RA_1LD0LF_0LB0RE_1LF1RE_0LG1LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_06 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RC_0RC1LA_0LF1LF_0LG0RB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_07 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD1RC_0LE1LG_1LB1RF_0RB---_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_08 : ~halts (TM_from_str "1RB1LE_0LC0RE_0RA1LD_0LE---_1LF0RG_1LA0LB_1LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_09 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD1RG_1LE1RA_0RF1LF_1LB0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_10 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RB_1RG0LE_0RG1LF_0LA0LB_0RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_11 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_0RC1LF_0LG0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_12 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LB1RA_0RF1LE_0LA0LA_1RG---_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_13 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LA0LD_1RA1LE_---0LF_0RB0LC_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_14 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LF1RD_1LE0RB_1LA1LD_---0LE_1RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_15 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RA_1LE1RG_0RD1LA_---1LE_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_418_16 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD1RG_1RA1LE_0RC0LD_---1LC_0RG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
