(* RRBA7_249.v — 13 machine-checked BB(7) RRBA proofs (shard 249) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_249_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LG1LA_1LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_249_01 : ~halts (TM_from_str "1RB1LA_1LC0RC_1RD0RD_0RE1RD_1LE0LF_0LA0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_249_02 : ~halts (TM_from_str "1RB0RE_0RC1LB_1RD0LB_1LE1RC_0LD1LF_1LG0RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_249_03 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RE0LD_0RE1LG_0RA1RF_1LD1RB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_249_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE1RD_0RF0RB_0LC1LA_0RG0LA_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_249_05 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD1RA_0RB0LE_0LF1LB_0RG0LD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_249_06 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RE0LD_1RE1LG_1LB0LF_1RA---_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_249_07 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LA1LE_0LC1RF_---0RG_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_249_08 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RE_1LF1LC_0LG1LF_0RB1LA_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_249_09 : ~halts (TM_from_str "1RB0LG_1LC1RF_1LD0LB_1LE0LC_1LA0RF_1LD0RA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_249_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_0RE1LD_1LE0LG_1RA0LF_0RA1LF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_249_11 : ~halts (TM_from_str "1RB1RE_1RC1RC_1LD---_0RF1LE_1RG0LD_1RF0RA_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_249_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RC0RD_0RA1LE_0LF0RG_0LB0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
