(* RRBA7_498.v — 13 machine-checked BB(7) RRBA proofs (shard 498) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_498_00 : ~halts (TM_from_str "1RB0RB_1RC1LB_1LD1RA_1LE0LD_0RA0LF_0LG0LA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_498_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RB_0RG1LB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_498_02 : ~halts (TM_from_str "1RB0LE_1LC1LA_1RD0LB_---0RE_1RF1LG_0RA0RA_0LG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_498_03 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LB_0LF1LA_1RC0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_498_04 : ~halts (TM_from_str "1RB0RA_1LC1RB_0LE1LD_1LA1LE_1RF0LC_0RD0RG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_498_05 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RC_0RB1LE_0LF0LA_1LC0LG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_498_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LB0LA_---0RF_1RD0LA_0RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_498_07 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD0RB_1LE0RC_1LC1LF_1LG0LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_498_08 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LE1LG_1LF---_1LA0RA_0LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_498_09 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RE_0LE0LB_1LG0LF_1LD1RB_1RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_498_10 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RA1LA_0LG1LE_1LF1LC_0RA---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_498_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD1LD_1RB1LB_1RA0RF_0LB0LG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_498_12 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RE_1LE1LB_0LA1RF_0LA0LC_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
