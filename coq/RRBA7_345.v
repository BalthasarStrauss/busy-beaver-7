(* RRBA7_345.v — 11 machine-checked BB(7) RRBA proofs (shard 345) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_345_00 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD1LF_1LE0RB_1LA0LA_0LG---_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_345_01 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF0LD_1RE1LB_1LF---_0RD0RB_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_345_02 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0RD_0LA0RB_0LF0LB_0LG0LD_1RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_345_03 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LA0RG_1LC1LE_0LF1LD_0RG---_1RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_345_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LA1LD_0LB1LB_0RF1RF_0LG0RE_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_345_05 : ~halts (TM_from_str "1RB0LA_1LC0LB_0RD1LA_1RE0RC_0RF0RF_1RG1RE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_345_06 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LB1RD_1RC1LG_1LF0LB_1LD0RF_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_345_07 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LC0LD_1LE1LG_1RE1LA_0RA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_345_08 : ~halts (TM_from_str "1RB0RB_1LC1RD_1RD1RA_1RG0LE_---0LF_0RA1LD_1LG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_345_09 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RD_1LE1RB_0RF0LB_---1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_345_10 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_1LC1LG_---0RF_1RG1RC_1RB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
