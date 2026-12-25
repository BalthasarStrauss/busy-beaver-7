(* RRBA7_480.v — 30 machine-checked BB(7) RRBA proofs (shard 480) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_480_00 : ~halts (TM_from_str "1RB0RB_0RC0LA_1RD1RC_1LE0LF_---1LF_1LB1LG_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_01 : ~halts (TM_from_str "1RB0RD_0RC1LE_1LD1RA_1LB1RD_1LF1LG_1LA---_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_02 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0RF_0LA0RG_1LD1LB_1RC---_1RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_03 : ~halts (TM_from_str "1RB1LC_0LC0LF_1LA0RD_1LE1RC_0LB1RF_1LG1RD_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_04 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_0LF0LC_0RF0RB_1LG1RE_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_05 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD1LF_0LE0RG_1LC1LA_---0LD_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_06 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC1LE_1RE0RA_0RF0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_07 : ~halts (TM_from_str "1RB---_0RC0RB_1RD0RE_0RE0RA_1LF0LE_0LG1RB_1LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_08 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0LG_1LE0RG_0RF0LE_1RD---_1RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_09 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LG1LD_1RE0LF_---1RD_0RF1LA_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_0LA0LE_1LF0RE_0RB0LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_1LE1LA_1RB0LC_1RE0LG_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_12 : ~halts (TM_from_str "1RB0RA_0RC1LG_1RD0RD_1LE1RD_0LB1LF_0LA0LE_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_13 : ~halts (TM_from_str "1RB0RC_1RC1RF_0RD---_1LE0LG_0RB1LB_1LG1RF_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LF_1RA1RG_0LE1LA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_15 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_0RG1LE_0LF0LA_0RA---_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_16 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD1RB_1RG0LE_0RG1LF_0LA0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_17 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE0RF_0LB0LC_0RG---_0RF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_18 : ~halts (TM_from_str "1RB---_0LC0RD_1LE1LD_1LC0RG_0RF1LA_1LB1RD_0LF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_19 : ~halts (TM_from_str "1RB---_1RC0LD_1LC1RB_0RB1LE_0LA0LF_0LG1LF_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_20 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA0LF_1RA1LB_1LC---_0RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_21 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD1RF_0RE1LA_1LB1LF_1LG0RB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_22 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RG1LA_0RA1LE_0LF1LC_0LG---_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_23 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1RF_1LG0LE_0RC0LF_0RB1LE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_24 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RG1LE_0RC0LA_0LF1RA_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_25 : ~halts (TM_from_str "1RB0RA_1LC1RC_1RA0LD_1LE0LF_1LB0LC_0RG1RD_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_26 : ~halts (TM_from_str "1RB1LB_1LC---_1LE0RD_1LF1RC_0LA0LF_0LG0RA_0RG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_27 : ~halts (TM_from_str "1RB1LC_0RC1LE_1LD0RF_1LA1LG_0LD0LA_0LD0RE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_28 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_0RE---_0LE0LF_1RG1RC_0LG1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_480_29 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF0LD_1RD1LE_0RB0LF_1LG1RF_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
