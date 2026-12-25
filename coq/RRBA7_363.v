(* RRBA7_363.v — 19 machine-checked BB(7) RRBA proofs (shard 363) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_363_00 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LD1LA_1RA0RE_0LF1RG_0LC0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_01 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LE0LD_1RD0RB_1LD1LF_1LA0LC_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_02 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1RG_0LB1RF_0RD0LC_0RG---_1LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_03 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_0RC1LE_1LB1RC_1LG1RD_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_04 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LF_0LE0RG_0LA1LF_1LE1RD_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_05 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LB1LD_1LE0LA_1RE1LB_1RD1RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_06 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RE1RD_0RA0RB_1RA1LD_0LG1LF_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_07 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LD0RF_1RA1LE_0LG1LF_0RB1LA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_08 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_1RE---_1LF0RB_0LG1LA_1RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_09 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0LE_0LA0RC_0LC0LF_0RF1LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_10 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RA0LD_0LB0LA_1RB1RF_0RG0RF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1RA1LE_1LF0LC_1LA0RA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_12 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_0LF1LA_0LC0LG_1LB---_0RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_13 : ~halts (TM_from_str "1RB1RE_0LC---_1LE0RD_1RC1RG_0RG0LF_0LC0LD_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_14 : ~halts (TM_from_str "1RB0LC_1LB1RA_0RA1LD_1LE1LF_0RF---_0LG1LA_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_15 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RC_1LE1LF_---1RC_0LA0LG_1RD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_16 : ~halts (TM_from_str "1RB1LC_1LA---_1RD0LE_1RF1RC_0RF1LC_1RG1RB_0LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_17 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0LB_1LE0LG_0RF1LC_1LG1RF_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_363_18 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_1LB0RA_1LF1LC_0LB0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
