(* RRBA7_400.v — 16 machine-checked BB(7) RRBA proofs (shard 400) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_400_00 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RC_1LE1LF_---0RD_0LA0LG_1LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RA0LB_0LE---_1RF0LA_1RG0RG_0LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_02 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RD_0LA1LC_1LG1LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_03 : ~halts (TM_from_str "1RB1LE_0LC0RA_0LF1LD_1RA1LG_0LB1LE_0RF0LD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_04 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_1LD1LC_1LD1RC_0LG---_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_05 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_1RE1LG_1LF1RE_---1LC_0RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_06 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RG_1LA1LE_---1LF_1LC1LD_0RB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_07 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RA0RD_0RE1LE_0LB0RG_1LB0RC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_1LB1LE_1LF0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_09 : ~halts (TM_from_str "1RB1LE_1LC0RE_0RD0LC_1RA---_1RF1LF_1RG0LE_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_10 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RB_1LE1RD_1LB0LG_1RG0LE_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_11 : ~halts (TM_from_str "1RB1LB_1RC1LB_1LD0RC_1LF0LE_---0RA_1LG1RE_0LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_12 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LE_---0LE_0RG1LA_1LA1RA_0RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_13 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RC_1LE0RC_0LB1LF_1LC1LG_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_14 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RE1LD_1RA0LC_1RE0RA_1LC1RG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_400_15 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0LF_1RG0LE_1RD0LF_1LG1LD_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
