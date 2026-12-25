(* RRBA7_450.v — 16 machine-checked BB(7) RRBA proofs (shard 450) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_450_00 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0RE0LE_0RA1LB_0LA0RB_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_01 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RE0LE_0RC1LF_0RC0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_02 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD1RC_1RB1LE_1LG1LF_0RB0LD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_03 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RF0LD_1RD1LE_0RB0LF_1LG1RF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LG_1RB0RA_0LC0RE_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_05 : ~halts (TM_from_str "1RB0RB_1RC1RB_0LC1LD_1LF1LE_0LD0RG_1RG0LE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_06 : ~halts (TM_from_str "1RB0RG_0LC1LB_1LD0RD_0RE0LB_0LF1RF_1RC0RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_07 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RE_1RE1RD_1RF0LD_1LG0LA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_08 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LD0LB_0LE0RC_1RF1LD_0RA0RG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_09 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_0RE0LA_0RB---_1RA0RE_0LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_10 : ~halts (TM_from_str "1RB0LC_0LA0RG_1RD---_1LE1RG_0LF0LE_0RG1LB_0RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LA1LE_0LB0LF_0RD0LD_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_12 : ~halts (TM_from_str "1RB1RF_0RC1RC_1LD1RA_1RB0LE_0LB0LF_0RD0RG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_13 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD1RF_0LA1LE_---0LA_0RG1LF_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_14 : ~halts (TM_from_str "1RB1RA_1LC1RA_0RE0LD_1LB1LG_0RB1RF_---0RA_0LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_450_15 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RG_1LE1RE_1RA0LF_1LE1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
