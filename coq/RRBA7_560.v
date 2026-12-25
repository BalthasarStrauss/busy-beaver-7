(* RRBA7_560.v — 16 machine-checked BB(7) RRBA proofs (shard 560) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_560_00 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RF_1LA1LF_---1RF_0LA1RG_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_01 : ~halts (TM_from_str "1RB1RA_1RC1LB_1RD1LF_1LE0RA_0RC0LE_0LC1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_02 : ~halts (TM_from_str "1RB1RA_1LC1RF_1RE1LD_1RE1LG_---0LB_0RA0LG_1LE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_---0LD_0RE0LE_0RA1LG_1LA0RF_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_04 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LC1LD_1LA0RE_1LC1RD_0LG---_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_05 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_1LE0LF_0RB---_0RD1LA_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_06 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LA1LD_1LE0LC_1RF1LE_---0RB_1LC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_07 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LD1RC_1LA1LE_0RB0LD_0RG0RF_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_08 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG0RE_0LB0LF_1RA---_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_09 : ~halts (TM_from_str "1RB1RD_0LB0LC_1LD1LE_1RA0RA_1LF0LC_0LC0LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_10 : ~halts (TM_from_str "1RB---_0LC1RC_1LD0LD_1LE0RF_1RD0LB_0RE1RG_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_11 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LB_1RA0LD_---1LC_0LG1RB_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_12 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_0LE0LC_1RA1LF_1RG1RB_1RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_13 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_1RA1RE_0LF1RB_0RF1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_14 : ~halts (TM_from_str "1RB1RD_1LC---_1RG0LD_1RE0LF_1RA1RA_0RC1LC_0RD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_560_15 : ~halts (TM_from_str "1RB---_1RC0RG_0LC1RD_1LE0RA_0RA1LF_1RG0LE_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
