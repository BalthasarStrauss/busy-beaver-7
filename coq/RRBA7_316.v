(* RRBA7_316.v — 14 machine-checked BB(7) RRBA proofs (shard 316) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_316_00 : ~halts (TM_from_str "1RB0RB_0RC0LF_1LD1RC_1LE1LB_0LA1LD_1LG1LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_01 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD0RA_0RE0LD_1RG1RF_0RB---_1LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RB0LD_0RC0LC_1RA---_0RE0LG_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_03 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA1LD_0RE1LE_1RA0LF_1RC0LD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RE0LD_0LB1LE_0LD0RF_0RA---_0LG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_05 : ~halts (TM_from_str "1RB0RD_0RC---_0LD1RE_0RE1LF_1LD1RC_1LD0LG_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_06 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RG1LD_1LA0LE_1LF0RE_0LC0RF_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_07 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RG_1LE0LF_0RG0LD_---0RC_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_0RB1LE_1RC0LF_0LG0RF_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_09 : ~halts (TM_from_str "1RB1LB_0LC1RD_0LA0LD_1LA0RE_1RG1RF_0LD---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_10 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD1RF_0RE1LB_1LF1RG_1LB1RB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_11 : ~halts (TM_from_str "1RB1LF_1LC---_1LD1RD_1RG0LE_0LA0LF_0RD0RB_0RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1RA_1LB1LE_0RF0RB_0RB1RE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_316_13 : ~halts (TM_from_str "1RB0RE_1RC0LG_1LD1LE_---0LC_1RF1RA_1LB0RB_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
