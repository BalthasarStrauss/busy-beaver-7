(* RRBA7_497.v — 19 machine-checked BB(7) RRBA proofs (shard 497) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_497_00 : ~halts (TM_from_str "1RB---_0RC1LD_0RD0RE_1LB1LG_1RF0LA_1LD0LF_1LE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_01 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RF1LD_1LA1LE_1LF0LC_0RA0RG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_02 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD---_1LE0LG_0RF1LB_1RD1RF_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_1LA1LF_1LC0RA_---0LG_1LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_04 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LF1LD_1LE0LC_0RB0RA_1RF0RE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_05 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_1RG0RF_0LC0LE_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RB_0RG1LB_1LE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_07 : ~halts (TM_from_str "1RB0LD_1LC0RA_0RD1LB_0RE0LC_0LG0RF_---0RG_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_08 : ~halts (TM_from_str "1RB0LE_0RC1LD_1RD1RE_1LA1LB_1RA0RF_0LD1RG_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_09 : ~halts (TM_from_str "1RB1LG_0LC1RC_1LF1LD_0LE---_1LA0LB_0RG0RF_1LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_0LE---_0RC1LB_1LG1LE_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_11 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_0RF1RE_0LF1RB_1LA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_12 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF1LD_1RA0LE_0RC1RB_1LC0RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_13 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_1LF1LE_---1LF_0LA0LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_14 : ~halts (TM_from_str "1RB0LG_1RC1RG_1RD---_1RE0LA_1LF0RD_0RB1LA_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_15 : ~halts (TM_from_str "1RB0LC_1LC0RG_0LD0LB_1RE0RE_1RF1RA_1LA0RE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_16 : ~halts (TM_from_str "1RB1RG_1RC---_0RD1LE_0LE0RA_1LF1LC_1LC0LF_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_17 : ~halts (TM_from_str "1RB1RF_1LC1LG_1RA0LD_1LE1LF_0LB1LC_1LD0RA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_497_18 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LE1LC_0RC0RF_1RG---_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
