(* RRBA7_966.v — 30 machine-checked BB(7) RRBA proofs (shard 966) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_966_00 : ~halts (TM_from_str "1RB1LB_1LC1RF_0LG0LD_1LE---_1LA0RF_1RE0RF_0LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_01 : ~halts (TM_from_str "1RB1RD_1LC---_0LG0RD_1RF1RE_1LF0RA_1RD1LG_1LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_02 : ~halts (TM_from_str "1RB1RE_1LB0LC_0LD0LD_1LE1LD_1LF0RA_1RA1RG_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_03 : ~halts (TM_from_str "1RB1RF_1LC1RG_---1LD_1LE0RF_0RA0LF_0LC1RB_1RF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_04 : ~halts (TM_from_str "1RB---_0RC0RC_1LD1RC_1LE1LF_0LG0LA_0RB0LD_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_05 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0LE_1LB1RC_0LG1LF_0LA1LB_1RB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_06 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0LD_1LC0LG_1LA1RC_1LD1RF_0RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_07 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_0LF0RB_0RE1LD_0LG0LC_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_08 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_1RB0LE_1LB1LF_1LA0RF_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_09 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0LB_1RE1RD_1LC1LE_1LG0LA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_10 : ~halts (TM_from_str "1RB0LC_0RC1LF_1LD0RD_0RE---_1LF1RE_0LA1LG_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1RF_0RD1LC_1LG1RB_0RE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_0LE0RD_1LF1RG_0RB1LA_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_13 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RA1LD_0LE1LA_1RE0LF_0RF0RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_14 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD---_0RD1RE_1LF1RG_0LD1LG_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_15 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LF_1LE0RG_0LF0LC_0RB1RA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_16 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LF1LA_0RA1LE_1LG1LC_1RD0RD_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_17 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_0LA0LF_0RB1LG_0RB1LD_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_18 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RF_1LG1LE_1RF0LB_0RC1RB_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_19 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LF1LD_1LA0RE_1LC1RD_0RF1RE_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_20 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RA1LD_0LE1LC_1RF---_0RG1LF_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_21 : ~halts (TM_from_str "1RB0RA_0LC0LE_0LD1LC_1RD0RA_0RA1LF_1LG---_0RD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1LE1LE_1LF0LF_1LG0LC_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_23 : ~halts (TM_from_str "1RB0RB_1LC---_1RG1RD_1LF0RE_0LD1RC_1LG0LF_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_24 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD0RE_1RA0LF_1LB1RC_0LG---_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_25 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_---0LE_1RB1LF_1LA0LG_1LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_26 : ~halts (TM_from_str "1RB1LE_0LC---_0RC1RD_1LE1RF_1LG0RD_1LA0RD_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_27 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD0RC_0RF0LA_1LB0LG_1RA0LA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_28 : ~halts (TM_from_str "1RB1LF_0LC0RD_0RC1LA_1RE0RE_1LF1LC_1LF0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_966_29 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD1RG_1RE---_1LA1RC_0RE0LG_0LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
