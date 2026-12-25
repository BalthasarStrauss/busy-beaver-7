(* RRBA7_291.v — 13 machine-checked BB(7) RRBA proofs (shard 291) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_291_00 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RF0LD_1LE1LB_1RF0LC_0LD0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_291_01 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LG_1RE0LE_1LA0RC_1LD0LG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_291_02 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0LC_0RE0RA_0RB1RF_1RA0LG_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_291_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1RA1LE_0LC0RD_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_291_04 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RB_0RA0RE_0LC1LF_1RE0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_291_05 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0RA_1LB0LE_0RF0LB_0RC---_1LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_291_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1RB_0RB1LA_1LD0RE_1LE0LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_291_07 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RE0LD_0LC1LF_1LA1LB_---1LG_1LE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_291_08 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_0LE1LF_---1RF_0LA0LG_1LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_291_09 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LA_0LG1RE_1LC1RE_0RB0LC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_291_10 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD0RA_1LE1LA_1RG0LF_1LC---_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_291_11 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1LE_1RC0RG_1RF0LF_1RG0LC_1RB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_291_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LF0RB_0LA0RC_0LC---_1LG0LG_1RD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
