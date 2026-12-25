(* RRBA7_438.v — 14 machine-checked BB(7) RRBA proofs (shard 438) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_438_00 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE1RA_0LA1LC_0LE0RG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_01 : ~halts (TM_from_str "1RB0RB_0RC0LD_1RD0LB_0LE1RC_---1LF_1LG1LG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_02 : ~halts (TM_from_str "1RB1LB_0RC1LG_1LD1LA_0LE0RE_0RF0LC_0RF0RA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_03 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RE_1LE1RG_0LF0LE_0LA0RB_0LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_04 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0LF0LC_0RF0RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_05 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD0RD_1LE1RD_1LF1LB_0LA---_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_06 : ~halts (TM_from_str "1RB0LB_0RC1LC_0RD0RD_1RE0LF_1LB1RD_1LD1LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_07 : ~halts (TM_from_str "1RB0LC_1LC1RC_1LD0RB_1LF1LE_1LF---_0RB1LG_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_08 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RA1LD_0LC0LF_0RG0LC_0LE0LB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_09 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD1RB_1LA0LF_0RF1LB_1RG---_1RD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1LC_1LE1RF_0RF1LA_1RG1RD_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_11 : ~halts (TM_from_str "1RB1LD_0RC1LF_0RD0RF_1RE0LA_1LF1RD_1RG1LA_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_12 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LF0RD_0LC0RE_1LD0RG_1RA1LB_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_438_13 : ~halts (TM_from_str "1RB0LF_1RC1RC_0RD1RE_1RE0LA_1LD1RA_---1LG_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
