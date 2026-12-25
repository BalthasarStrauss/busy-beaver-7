(* RRBA7_466.v — 12 machine-checked BB(7) RRBA proofs (shard 466) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_466_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_0RE0RD_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_466_01 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LC0RA_0LE1RF_0RA0LG_1RC---_1LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_466_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RD0LD_0LB0RE_0RA1LF_0LE0RG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_466_03 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LD0RB_0RB0LE_1LA0LF_0LD1LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_466_04 : ~halts (TM_from_str "1RB---_1RC1LG_1LD1RE_1LF1LC_0LB0LF_1RD0RB_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_466_05 : ~halts (TM_from_str "1RB0LB_0LC1RG_0RC1RD_1LE1RF_0LC1LF_1LA0RD_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_466_06 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RG_0RF0LE_0RD0LD_1RA1LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_466_07 : ~halts (TM_from_str "1RB---_0LC1RA_0LF0RD_1RE0RG_1LF0RE_0LG1LD_1RD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_466_08 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1LG_1LD0LE_1LG1LF_1LE0RC_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_466_09 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD1RB_1LF0LE_0RA0LC_0RC0LG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_466_10 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RB1LB_1RE0LF_---0RA_0LG0LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_466_11 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE0LD_0RE1LC_1RA1RC_1LA1RG_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
