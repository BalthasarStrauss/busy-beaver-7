(* RRBA7_545.v — 11 machine-checked BB(7) RRBA proofs (shard 545) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_545_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RF_0LE0LD_1RE0RC_0LC1LA_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_545_01 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LA1RD_1RE0LA_1RC0RA_0RA1LC_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_545_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LA1LA_0RE1RD_1RA---_0LG0LF_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_545_03 : ~halts (TM_from_str "1RB0LE_1LC1RA_1RB0LD_0RB1LA_0RF0LC_0RG---_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_545_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RE_0LA0LC_1RF1LA_1LB0RB_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_545_05 : ~halts (TM_from_str "1RB---_1LC0RB_1LE1LD_1RB0LG_0LC1LF_1RF0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_545_06 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1RB0LB_0LG1LD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_545_07 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD0LA_1RE1LG_---0RF_0RB0LG_1RG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_545_08 : ~halts (TM_from_str "1RB---_1LC0RE_1LG1LD_0RB0RF_1RA1RE_0LC0LF_1LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_545_09 : ~halts (TM_from_str "1RB0RC_0RC---_0RD0LG_1LE1RD_1LC1LF_0LA0LE_1RF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_545_10 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RG_1LE1RB_0RF0LB_0RB1RF_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
