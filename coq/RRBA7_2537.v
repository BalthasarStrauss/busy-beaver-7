(* RRBA7_2537.v — 30 machine-checked BB(7) RRBA proofs (shard 2537) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2537_00 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RA_1LE0RG_1RG0LF_1LC0LG_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_01 : ~halts (TM_from_str "1RB---_0RC1RC_0LD1RG_1RE0LG_1RF0LB_1LE1RB_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_02 : ~halts (TM_from_str "1RB---_0RC1RF_1LD0LA_1LE0RB_1RE1LF_0LG0RD_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_03 : ~halts (TM_from_str "1RB---_1LC0RB_1RF0LD_0LE1LF_0RC1LA_1LD0RG_0LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_04 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0LB_1LE1RA_1LF0RF_1RB0LD_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_05 : ~halts (TM_from_str "1RB---_1LC1LB_1RF0LD_0LE0LE_1LF1LC_1RG0RG_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_06 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_1LE0RE_0LF1RA_0RG0LG_1LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_07 : ~halts (TM_from_str "1RB---_1RC1LG_0LD1RF_1LD0LE_1LG1LF_1LE0RC_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_08 : ~halts (TM_from_str "1RB0LB_0LC1RC_1RA1LD_1LE0RF_1LF0LB_1LC1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_09 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA0RD_1RA1LF_1LB---_0RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_10 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA1RF_1RA1LF_1LB---_0RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_11 : ~halts (TM_from_str "1RB0LB_1LC1RA_1LE1RD_1LG0RC_0LF0LB_1LA0LC_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_12 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RF0LD_1RE1LG_1RA1RA_1RD1RC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_13 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0RA_1LB0RE_1RB1RD_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LA_1RE0RF_---1RF_1RG0RC_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_15 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LF_1LB1LG_1RC1RB_1LC1RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_16 : ~halts (TM_from_str "1RB0LC_1LA1LF_0RD---_1LE1RF_1RD0LB_1LB0RG_0LD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_17 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_1RD1LE_---0LF_0RF0RG_1RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_18 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE0RG_1LB0RB_1LE1RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_19 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE1RB_1LB0RB_0LG1RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_20 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0RE1LA_1LE0LF_0LG1RA_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_21 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LA1LE_0RG0RF_1LA1LF_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_22 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LF1LE_1RF1LA_---0LG_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_23 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LG1RC_1RF0LF_1LG0RA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_24 : ~halts (TM_from_str "1RB0LD_1LC1RC_0RG1LA_1LF0LE_1LF---_0LC0RG_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_25 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1RF1LB_1RA1RG_0LF1LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_26 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RG_1LF1LE_0LD0RF_0RC0LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_27 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF---_1LG0RB_1LF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_28 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RE1LA_1RF1LG_---0RB_1LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2537_29 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB1RF_1RG1RB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
