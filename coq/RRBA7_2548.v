(* RRBA7_2548.v — 30 machine-checked BB(7) RRBA proofs (shard 2548) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2548_00 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LD0RA_1RE1LA_0RB0RD_---1LG_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_01 : ~halts (TM_from_str "1RB1LF_1LC0RC_0LA1RD_0RE0RD_0LF0LB_0LG1LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_02 : ~halts (TM_from_str "1RB1RA_0LC0RD_1LA1LC_0LB1RE_0RF0RG_1LC---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_03 : ~halts (TM_from_str "1RB1RB_0LC1RF_1LA1LD_0LE---_1RF1LF_1LG0RA_1LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_04 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RA_1LE1LE_1RG0LF_1LC0LG_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_05 : ~halts (TM_from_str "1RB---_1RC0LC_1LD1LF_0RE1LB_0RG1RA_1RD0LF_1RG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_06 : ~halts (TM_from_str "1RB---_1RC1LC_0LD0RE_1LG1RE_1LF0RG_0LB1LB_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_07 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0RA_0LE---_0RE0LF_1LB0RC_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_08 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LA1RD_0RC0RB_1LF1RA_---1LG_0LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_09 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LF1LE_1RF0LB_---0LG_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_10 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LF1LA_0RE0RG_0LB0RA_1RD1LB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_11 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LD1LF_1LE0RG_1RG0RA_0LC---_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_12 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE1LD_1LA1RA_0RC1LG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_13 : ~halts (TM_from_str "1RB0LG_0RC0LE_1LD0RF_1LB0RA_1LC1LG_---1RD_1RE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_14 : ~halts (TM_from_str "1RB0RB_0RC0LD_0LD1RA_1LC1LE_0LA1LF_1LG---_1LE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_15 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB0RA_1LG0RE_1LD0LF_1LE---_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_16 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0RA_0LE1LE_1RC1LC_0LC0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_17 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RF0LD_1LE0RB_0LB1LB_---0RB_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_18 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LG1LA_1RE1RE_0LF1RB_0LA1LF_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_19 : ~halts (TM_from_str "1RB1LD_1LC---_1RE0LD_0LC0LE_0LF1LA_1RG0RF_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_20 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LC0LD_0LE---_1LF0RB_1LA0LF_1LG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_21 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1LG0RA_1LC0LE_0LD1RC_1LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_22 : ~halts (TM_from_str "1RB1LG_1RC---_1RD1RB_1LD0RE_0RF1LF_0LG0RC_0LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_23 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD1RB_1LA0RF_0LA0LB_1RD0LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_24 : ~halts (TM_from_str "1RB1RA_0RC0RF_0LD0LE_1LE0LA_0RA1LD_0RG1LF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_25 : ~halts (TM_from_str "1RB1RA_1RC1RG_0LD1RG_---1LE_0LG1LF_0LA0LC_0RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_26 : ~halts (TM_from_str "1RB1RC_1LA0RF_1LE1LD_---0LE_1LB1LC_0RA0RG_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_27 : ~halts (TM_from_str "1RB1RC_1RC1LE_1LD1RD_0RE0LB_0RF0LA_0RB1RG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_28 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RA1LD_1RA0LE_0RA1LF_1RF0LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2548_29 : ~halts (TM_from_str "1RB1RD_1RC1LF_0RD---_1LE0RA_1LF0LG_1LE0RB_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
