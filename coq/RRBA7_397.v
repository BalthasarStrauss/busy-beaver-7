(* RRBA7_397.v — 19 machine-checked BB(7) RRBA proofs (shard 397) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_397_00 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RE0LD_1LB0LC_1RD1RF_1LA1RG_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_02 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD1RC_1LA1RF_---1LD_0RG0LD_0LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_03 : ~halts (TM_from_str "1RB0LB_0LC0RD_0RC1RD_1LE1RF_---1LF_1LA0RG_1LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_04 : ~halts (TM_from_str "1RB0LE_0RC1LC_1LD1RC_0LA1LA_0RF1LF_1LG0RB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_05 : ~halts (TM_from_str "1RB1RA_1LB0RC_1RD0RD_0LE0RC_1LF1LE_1LG---_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_06 : ~halts (TM_from_str "1RB0RE_1RC0LG_0LD0LA_1LC1LE_1RF0LB_1LD0RF_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_07 : ~halts (TM_from_str "1RB1LB_0RC1LE_1LC0RD_1LA1RD_0LF0LA_1RG1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF0LD_1LA0LA_1RA0LA_0RG0RC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_09 : ~halts (TM_from_str "1RB0RC_1LA0RE_---0RD_1LE0LG_0RF1LC_1LG1RF_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_10 : ~halts (TM_from_str "1RB0RD_0RC1LG_0RD1RC_1LE0RF_0LB---_1LF0LA_1LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_11 : ~halts (TM_from_str "1RB1LC_0RC0RD_1RD0LF_1RE1RC_0LA1RG_0RA1RE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_12 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE1LG_1LF1RD_0RF0LA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_13 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RE0LD_1LB1RG_1LF0RA_1RD0LE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_14 : ~halts (TM_from_str "1RB0RA_1LC0LB_0RF0LD_1LE---_0LB1LA_1LB0RG_1RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_15 : ~halts (TM_from_str "1RB0RD_0RC---_1LB1LD_0RE1LF_1LD1RE_1LG0LG_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_16 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LB1LD_0RE0LE_1LF1RE_---1LG_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_17 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LB1RC_0LE0LF_---1RF_0LG1LA_1RB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_397_18 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA---_1RF1LE_1LF0LD_0RA0RB_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
