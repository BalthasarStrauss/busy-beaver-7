(* RRBA7_574.v — 13 machine-checked BB(7) RRBA proofs (shard 574) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_574_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD0LC_1RE0LA_1RB0RA_1LG---_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_574_01 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD1LD_0RD0RA_1LA1LG_1RB0LD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_574_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RF0RD_0LB1LE_0LD---_0RA0RF_0LG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_574_03 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_0LF0LG_1RD---_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_574_04 : ~halts (TM_from_str "1RB0RB_0RC1LC_1LD1RC_0LA1LE_1LF0LG_0RA---_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_574_05 : ~halts (TM_from_str "1RB1RB_1LC0LC_0RD1LB_0RE1RD_0LF1RF_1RA0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_574_06 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LE0RF_---1RF_0LA1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_574_07 : ~halts (TM_from_str "1RB1RA_1RC1RG_0LD1LC_0RA1LE_---1LF_0RA1LG_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_574_08 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD1RD_1LE0LB_0RC1LF_0LE0RE_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_574_09 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0RA_1LE1RB_1RA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_574_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RG_1RF1LA_0RD1LA_---0RB_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_574_11 : ~halts (TM_from_str "1RB1LG_1LC---_0RD1LD_1LE1RF_1LC0RC_1RE1RA_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_574_12 : ~halts (TM_from_str "1RB0LF_0LC1RF_1LG1LD_1LE1LF_0RE1LA_1LD0RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
