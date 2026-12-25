(* RRBA7_470.v — 13 machine-checked BB(7) RRBA proofs (shard 470) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_470_00 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LA0LF_0RA0LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_470_01 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LE1LD_1LB1LA_1RE1RF_0RF0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_470_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RF0LE_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_470_03 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LD_0RC1RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_470_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RE1LE_1LF0LC_1LG0LE_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_470_05 : ~halts (TM_from_str "1RB---_1LC0RE_1RE1LD_0LB0LD_1RF0RA_1LG0LC_0LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_470_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0RE_1LG1LC_0LF1RC_1LB1LC_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_470_07 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1LE0LF_---0LA_0LA1LA_0RC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_470_08 : ~halts (TM_from_str "1RB1RA_1LC1RB_1RF1LD_1LA1LE_1LG0LC_0RA0RE_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_470_09 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0RD_0LF1LA_0LC0RB_1LB0LG_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_470_10 : ~halts (TM_from_str "1RB1RF_0LC1RC_1LG1RD_1RE0RA_0LF---_1RA0LG_0RC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_470_11 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LG0RD_0LB0RE_0LF1RC_1LD---_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_470_12 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD1RF_0RC1LE_1RA0LD_---0RA_1LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
