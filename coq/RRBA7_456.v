(* RRBA7_456.v — 18 machine-checked BB(7) RRBA proofs (shard 456) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_456_00 : ~halts (TM_from_str "1RB---_0LC1LB_0RG1LD_1RE0LC_0RF1RD_1LA1RA_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_01 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RC_1LE1LB_1LF---_1RG0RG_0RC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_02 : ~halts (TM_from_str "1RB0RF_1RC0RE_1RD0RA_0LE0LG_1RA0LA_1LG---_0LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_03 : ~halts (TM_from_str "1RB---_1LC0RC_0LD1RC_1LG0LE_1RF1LE_1RG0RB_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF0LE_1LD0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_05 : ~halts (TM_from_str "1RB0RA_0RC1RB_1LD1RB_0LE1LF_---1RC_0LA0LG_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1LF_0LE---_0RB1LA_0RG1LC_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_07 : ~halts (TM_from_str "1RB1RA_1LC1LB_---1LD_1LE1LF_1RE0RA_0RE0LG_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_08 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD1LF_0LC0LA_1RF---_1LA1RG_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_09 : ~halts (TM_from_str "1RB1LE_0RC1LB_0LD1RF_1LA1RA_0LC0LG_1RC0LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_10 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RB1LB_1RE0LF_0RB0RA_0LG0LB_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_11 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LF_1RE1RA_1LC0RD_1LG0LD_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_12 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LD0LD_1LA0LB_0RC0RF_1LC1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_13 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RA_1RB0LE_0LD0LF_1LG0RF_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_14 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD0RA_1LE1LG_0LA0LF_1LE---_1LC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_15 : ~halts (TM_from_str "1RB1LD_1RC1RC_1RD1RA_1LE0LF_---0LA_0RG1RF_1RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_16 : ~halts (TM_from_str "1RB0RG_0LC0RD_1LD1LB_1LE0RG_1LF1RF_1LA1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_456_17 : ~halts (TM_from_str "1RB1RG_0LC1RD_---1LD_1LE1RF_0RD1LG_---0RA_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
