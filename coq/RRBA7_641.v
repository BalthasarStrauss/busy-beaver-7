(* RRBA7_641.v — 15 machine-checked BB(7) RRBA proofs (shard 641) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_641_00 : ~halts (TM_from_str "1RB1LB_0RC1LF_1LB1RD_1RE0LB_1RC1RG_1RC0LA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RA_0RA1LE_0LG1LA_---1LA_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_02 : ~halts (TM_from_str "1RB0LE_0LC0LB_1LG1LD_1RA---_1LB0RF_0RG0RG_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_03 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_0LB0LE_1LF0LD_1LG1RC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_04 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RG1LD_1LE0LG_1RB0LF_1LC1LD_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_05 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_0LF1LG_---0RC_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_06 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LB0LF_---1RE_0RG1RC_0RF0LE_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_07 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LG_0RE---_1LA1RA_1RF1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_08 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RA0LD_1RA0LE_1RC0LF_0RF1RB_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_09 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD1RD_1RA0LE_---1LB_0RG1LE_0RF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_0LE1LF_1RC---_1LG0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RD1LD_1LC1LE_1RB0LF_0LG0LD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_12 : ~halts (TM_from_str "1RB1LC_1LA---_1RD1RG_0RA0LE_1LG1LF_1RG0LE_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_13 : ~halts (TM_from_str "1RB1RF_1RC1RD_1RD---_1LE1RF_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_641_14 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LC0LD_1LA1LE_1LD0RB_1RB0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
