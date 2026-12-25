(* RRBA7_647.v — 15 machine-checked BB(7) RRBA proofs (shard 647) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_647_00 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0RE1LE_0LC0RF_1RG1RD_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_01 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LG_1LA1LE_1LF1LA_0LD---_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_02 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RB_0LD1LE_0LF1LB_---0RC_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_03 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RC1RD_1LE1RF_1LE1LF_1LA0RD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_04 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RA0LD_0RE1LE_0RB0LF_---1LA_1LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1RA1LE_1LF0LC_1LA0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_06 : ~halts (TM_from_str "1RB1LA_0LC0RF_0LA1LD_0LE0LG_1RC---_1RA0RE_0LG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_07 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RD0RA_1RF0RA_0RA0RG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_08 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0RD1RE_1LF1RB_---1LB_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_09 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RC0RA_1LE1RD_1LF1LB_0RD1LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_10 : ~halts (TM_from_str "1RB1LB_0RC0LD_1RD1RC_1LE1LF_---1LA_0RG0LF_1RG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_11 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RF1RE_1LF0RC_---0RG_1RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_12 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LG1LD_0LE0LA_1RF0RF_0RB1LC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_13 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_0RE1LE_1LF0LD_1RF0RA_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_647_14 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1RE---_1LF0RB_0RD1LA_1LF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
