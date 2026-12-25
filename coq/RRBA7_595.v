(* RRBA7_595.v — 13 machine-checked BB(7) RRBA proofs (shard 595) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_595_00 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD0RB_0LC0LE_0LD1RA_1LG0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_595_01 : ~halts (TM_from_str "1RB---_1LC0RB_1LF0LD_1RE0LG_0RE1LA_0LC1LE_1RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_595_02 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RF1LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_595_03 : ~halts (TM_from_str "1RB0RA_0LC0LE_0LD1LC_1RD0RA_1LF1LE_1LG1LB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_595_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RB_1LE0LG_1RC1LF_0LD0RC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_595_05 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LB1RG_1RB0LE_0RF1LD_1RF0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_595_06 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LB1RC_1LC1LE_0LF0LA_---0RG_0RG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_595_07 : ~halts (TM_from_str "1RB1LE_0RC1LB_0LD1RF_1LA1RA_0LC0LG_1RC0LB_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_595_08 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD1RG_1RA1LE_1LF0LD_1RB0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_595_09 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RE0LD_1LE---_1LF1LA_1RF0RA_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_595_10 : ~halts (TM_from_str "1RB1LE_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_595_11 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RA_1LE0LF_0RG0LA_---1LE_0RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_595_12 : ~halts (TM_from_str "1RB0RG_0LC0RE_0LD1LC_1LA1LE_1LF0RG_1LD0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
