(* RRBA7_359.v — 16 machine-checked BB(7) RRBA proofs (shard 359) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_359_00 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_0LE1RG_1LD1LA_1LF1LA_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RE0RD_0LA1RC_1LA1RA_---1LG_1LD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_02 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD1RE_1RC0LA_0RF1RD_1LC1RG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_03 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA0LE_0LF0RF_1LG---_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_04 : ~halts (TM_from_str "1RB0RB_1LC0LE_0LF0RD_1LE1RD_1RG1LF_0LA1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD1LC_1LE0LG_1LA1LF_0RB0RC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_06 : ~halts (TM_from_str "1RB1LE_0LC0RA_0LF1LD_1RA0LG_0LB1LE_0RF0LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_07 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA0RB_0RF1LC_0LB0LA_---1RG_1RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_08 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0RG_1LA1RG_1LD1LF_1RC0LB_1LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_09 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1RD_1RE0LF_0LB1RC_---1LG_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_10 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD0LE_1LB0RF_1LF1LC_1RG0RA_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_11 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RE0RD_1LB0RB_1LC0RF_1RD1RC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_12 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD1RF_0LA1LE_---0RA_0RG1LF_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_13 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LA1LD_0LE---_0LC1LF_1RA0LG_0RF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_14 : ~halts (TM_from_str "1RB---_0LC1RF_1LE0LD_0RE1RG_1LA0LG_1LG0RB_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_359_15 : ~halts (TM_from_str "1RB1RE_1LB1RC_0RF1LD_0RF1LE_1RA0LD_1RG1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
