(* RRBA7_474.v — 18 machine-checked BB(7) RRBA proofs (shard 474) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_474_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA0LD_0RE1LD_0RF0LA_1RG0RB_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RG1LA_0RF0LC_1LD0LB_1RA1RA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_02 : ~halts (TM_from_str "1RB1RC_1LC1LG_0LD1RA_1LA0LE_---1LF_0LG1LD_1LB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_0RE1LG_0RF---_1RB1RA_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_04 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1LE1LG_1RF0RA_0RF0RA_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_05 : ~halts (TM_from_str "1RB1RF_1LC---_1LG0RD_0RF1LE_0LD1LC_0RG0RA_1LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_06 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_0LC1LE_0LF0RF_1RG1RB_0LE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_07 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LG_0LF1LB_1LF0RE_1LC0RA_1RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_08 : ~halts (TM_from_str "1RB0RF_0LC1LC_1LD1LB_1LE0RA_1RD1LA_1RA1RG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_09 : ~halts (TM_from_str "1RB---_0LC1LE_1RD0RD_0RE1LG_1RF0LD_1LF1RE_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_10 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_0RG0RF_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_11 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RA_1LE0LB_1RB0LF_1LD0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_12 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RG1LD_1LE1LA_0RD0LC_1RA0LB_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_13 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RB1LE_0LC0LG_1RE0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_14 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD1LA_---1LC_1RA0RF_1RC1RE_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_15 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LE0LE_0LF0RF_0RG1LC_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_16 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RE_1LC1RG_0RA1LF_0LG0LG_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_474_17 : ~halts (TM_from_str "1RB1RE_1RC1RC_1LD---_0RF1LE_1RG0LD_1RF0RA_1RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
