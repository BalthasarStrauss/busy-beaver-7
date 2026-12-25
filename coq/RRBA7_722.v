(* RRBA7_722.v — 14 machine-checked BB(7) RRBA proofs (shard 722) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_722_00 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RG_0RE1LA_1RF---_1RB0RB_1LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_01 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD---_1LE1RG_0RD1LF_1RA0LE_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_02 : ~halts (TM_from_str "1RB---_0LC1RE_0RF1LD_1RE0LC_1RF1RD_1LC1RG_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1LB1RG_1LC1LF_0RE1LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_04 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_1RE---_1LC1LF_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_05 : ~halts (TM_from_str "1RB0LG_0RC1RA_0LD0LD_1RE0RB_1RF---_1LG1RD_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_06 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0RA_1LE---_0RB1LF_1RA0LE_1LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_07 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD1RA_0RE1RF_1LF1LA_1RE0RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_08 : ~halts (TM_from_str "1RB1LF_0LC0RC_1LD1RC_0RA1LE_0LB1LG_1LA---_1LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_09 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RB1LD_1LA0LC_1RG0RA_1LA1RA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_10 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RA1RD_1LD1LB_1RF0LA_0RE0RG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_11 : ~halts (TM_from_str "1RB---_0RC0RC_1RD1RE_1LC0RG_1RC0LF_0RA1LE_1LG1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1RF_1LD1RE_0RC1LA_1RG---_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_722_13 : ~halts (TM_from_str "1RB0LF_1RC1LD_1LB0RD_1LC0LE_0RC1LA_0RG1LF_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
