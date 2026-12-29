(* RRBA7_3508.v — 21 machine-checked BB(7) RRBA proofs (shard 3508) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3508_00 : ~halts (TM_from_str "1RB1LF_0RC1LD_1RD0RA_1LE0RB_1RC1LA_0LG---_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RE1LD_1RA0LC_1RB---_0LA1RG_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_02 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD---_1RA0LE_0RA1LD_1LG1RF_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_03 : ~halts (TM_from_str "1RB0LC_1RC0RC_0LD1RG_1RA1LE_1LF0LD_0LG0RB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RG_0RE1LA_1RF---_---0RB_1LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_05 : ~halts (TM_from_str "1RB0LF_0RC0RF_0LD1RA_1LE0RE_1LF1LD_0RA0LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_06 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RB_1RE0LC_0LA1RF_1RA0LE_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_07 : ~halts (TM_from_str "1RB1RE_1LC1RC_0RB0RD_1LE1LD_1RF0LG_0LC1RA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_08 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD0RA_0LE---_1LB1LF_1RA0LE_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_09 : ~halts (TM_from_str "1RB0LF_1LC1RF_---0LD_1LE1LF_1RB1LA_1LD0RG_0LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_10 : ~halts (TM_from_str "1RB1RD_1RC---_0LA0RG_1LE0LA_0RB1LF_1RG0LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1LB1LF_0LD0LB_0LG---_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_12 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RE_---0LE_1LF1LB_1LA0RF_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_13 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0RF_1RE0LG_1RF1RC_1LD---_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RF1LD_1RE0LC_0RG1RD_1RA---_0LF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_15 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LD1LE_1RC0RG_1RF0LF_1RA0LC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_16 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_1LE1LC_1LF0RG_1LA0RD_1RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_17 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RF1LD_1RE0LC_1RF1RD_1RA1RB_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_18 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA---_1LE0LA_0RG1LF_1RA0LE_1RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_19 : ~halts (TM_from_str "1RB---_1LC1RE_0RF1LD_1RE0LC_1RG1RD_1RF0RE_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3508_20 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RF1LD_1RE0LC_1RF1RD_1RA1RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
