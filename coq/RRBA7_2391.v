(* RRBA7_2391.v — 30 machine-checked BB(7) RRBA proofs (shard 2391) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2391_00 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RF_1RC1LC_---0LB_1RB0RG_0LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_01 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD1RE_1LC1RG_1RC0LF_0RA1LE_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_02 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LC1LA_1RG0LA_0LF0LD_1RF0RE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_03 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RG_1LE0RC_1LF0LE_1RC0RG_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_04 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD0RB_1LE---_0LF0RB_1LB0LG_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_05 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_1RG0LE_1LB0LF_0LC---_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_06 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LD0RF_1RB1LA_1LC1LB_1RD1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_07 : ~halts (TM_from_str "1RB1RC_1LA0RC_---0RD_1RE1RG_1LF0LF_1LB1LG_1LE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_08 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0LD_0RE1LC_1RE0RA_1LF1RG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_09 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0LD_0RE1LC_1RE0RA_1LG---_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_10 : ~halts (TM_from_str "1RB1RC_1LC0LA_0RA0LD_1RE0LG_1RF1RA_0LE1RD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_11 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LG1RD_1RA0LE_0RF1LD_1RF0RA_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_12 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RF_1LB0RA_1LC1LF_1LE1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_13 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RF_1LB0RA_1LC1LG_1RC0LF_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_14 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD1RF_1LB0RA_1LC1LF_1LE1LG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_15 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RA_1RA0LE_0RB1LD_1LG---_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_16 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RA_1RA0LE_0RB1LD_1LG1RE_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_17 : ~halts (TM_from_str "1RB1RE_0RC1LF_1LD1RG_1LE1LB_1LF1RF_1RA0LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_18 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1LB_1LE0RA_1LF0RG_1RD0LC_1RF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_19 : ~halts (TM_from_str "1RB1RF_0LC0RB_1LG1RD_1LE1LF_1LA0LF_1LD0RA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_20 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD0RB_1LE1RG_1LF1RC_1RA1LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_21 : ~halts (TM_from_str "1RB1RF_1LB0RC_0RD1LD_0LE0RA_0LF0LG_1RA---_1RF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_22 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_0RE0RG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_23 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_0RG0RB_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_24 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LA1LD_0LE0RB_1RA0LD_0RG1RD_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_25 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD1LG_1LF0RE_---1RF_1LB0RA_1LC1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_26 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1RF0LE_1LB1LC_1LE0RD_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_27 : ~halts (TM_from_str "1RB---_0LC0RD_1LE1LD_1LC0RF_1RC1LA_0LG1RD_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_28 : ~halts (TM_from_str "1RB---_0LC1RD_0LG1RD_1LE0RC_1LF1LD_1RE1LA_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2391_29 : ~halts (TM_from_str "1RB---_0LC1RD_1LE1LD_1LC0RB_1RC0LF_0RF1LG_1LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
