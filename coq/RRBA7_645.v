(* RRBA7_645.v — 11 machine-checked BB(7) RRBA proofs (shard 645) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_645_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_0LG0RB_0RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_645_01 : ~halts (TM_from_str "1RB1RC_1LC0RA_0RE0LD_0LB0LA_1RG0RF_1RD---_0LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_645_02 : ~halts (TM_from_str "1RB---_1LC1RG_1LE1LD_1LC0LF_1RD0LD_0LB0RA_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_645_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LA1LD_1LC0LG_1RB0RF_0LD0LC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_645_04 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RC_1LF1LE_1LA1LG_0LD1RB_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_645_05 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RA0LD_0LB1LG_1RB0RF_0LF1RE_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_645_06 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1RB_1LE1LA_0LC1LF_1RF0RC_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_645_07 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_---0LE_1LF1LF_1LG0LG_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_645_08 : ~halts (TM_from_str "1RB0RE_0RC1LF_1LD1RC_0LA1LG_0RB---_0LE1LD_1RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_645_09 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LE0RD_1LC0RF_1LA0LG_0LG1LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_645_10 : ~halts (TM_from_str "1RB1RC_1LA0LE_1LD0RD_1LE0RA_1LF1LC_0LA0LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
