(* RRBA7_522.v — 13 machine-checked BB(7) RRBA proofs (shard 522) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_522_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD0LC_0RE0LA_0RB0RF_1RG---_0RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_522_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RD_1LA0LB_0LD1RA_0RA0RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_522_02 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RE1LD_0LC0RE_0RA0RE_1LA0LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_522_03 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD0RC_1RE0LA_0LB1RC_1LB0LG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_522_04 : ~halts (TM_from_str "1RB1RG_1LC1LD_1LA0LB_---0LE_0LF0RB_1RF0RG_0RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_522_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LG0LD_1LE0LF_1LA0RA_---0RB_1LD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_522_06 : ~halts (TM_from_str "1RB1RD_0LC1LA_0LG1LA_1RE0RD_1LF1RD_---1LG_1LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_522_07 : ~halts (TM_from_str "1RB1RB_1RC1LB_1LD0RC_1LF1LE_---0RA_1LG1RE_0LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_522_08 : ~halts (TM_from_str "1RB0LG_1RC1RE_0RD1LA_0RE1RD_1LF1RA_0LE1RC_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_522_09 : ~halts (TM_from_str "1RB1LD_1RC1RF_1LA1RC_1LG1LE_0RB0LA_1RF0RC_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_522_10 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LB1RD_1LE1RC_0LA0LF_0RD0RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_522_11 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD1RA_0LA1LE_0RB1RB_0RG1LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_522_12 : ~halts (TM_from_str "1RB0RD_0LC1RG_1LC0LD_1LE1LG_1LF1LA_0RE---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
