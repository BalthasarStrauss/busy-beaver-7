(* RRBA7_708.v — 30 machine-checked BB(7) RRBA proofs (shard 708) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_708_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF0RD_1LE0LE_0RB1LA_1LA0LG_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_01 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF1RA_1LA0LG_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_02 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LA_0RE0RC_1LF1LC_0LG0RG_0RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LF0LD_1RE1LF_0RD---_0RB0LA_0RE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_04 : ~halts (TM_from_str "1RB0RA_0RC1RD_1LC1RD_1RB0LE_---1LF_0LA1LG_0LE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_05 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD1RB_1LE0LF_1LF---_0LG0LF_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_06 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA1LF_1LC1RD_0LG0RC_0RB0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RB_1LF1LG_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_08 : ~halts (TM_from_str "1RB0LG_0LC1RF_1RF1LD_1LE1LG_1LF0RB_1RA1LE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_09 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD1RA_1LE0RB_1LF1LB_0LA0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_10 : ~halts (TM_from_str "1RB0RE_0RC1LG_0LD---_1LE0LE_0RA0LF_0LD1LA_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1RC1LF_1LA0RE_1LG0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_12 : ~halts (TM_from_str "1RB1LB_1LC1RD_0RA1LD_1RE0LF_0RF1RB_0RG0LC_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_13 : ~halts (TM_from_str "1RB1LC_0RC1RA_0RD0LD_1LE0RF_1LA0LA_0LE1RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_14 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RA0LD_0RD1LE_1LB0LC_---0RG_0RE1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_15 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC1LE_1LF0LG_1RG0RA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_16 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_1LA1RB_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_17 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_1LF0LB_0RE---_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_18 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LE1LA_1LC0RE_1LF0RD_0LB0LG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_19 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_1LE0RA_1LA1RE_1LG0LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_20 : ~halts (TM_from_str "1RB1LC_0LC0LE_1RD1LD_1LA0RF_---1LB_1LA1RG_0RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_21 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD0RA_0LG1LE_0LF0LF_1RB1LC_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_22 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_0LB0LE_1RF0RC_1LC0RG_1RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_23 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RF1LD_1LE---_1LA0LB_0RG1RG_0RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_24 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD---_1LE0RG_1LC1LA_1RG0LE_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_25 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LA0LE_0LA1LF_1LG1LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_26 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LB1RD_0LB1RC_1LB0LF_0LA0LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_27 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LA1LD_1RA0RF_1RD1RG_0LA0LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_28 : ~halts (TM_from_str "1RB1RD_1LC0RD_0RA0LB_1RE---_0LG0RF_1LG1RC_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_708_29 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RE_1LE---_1LA1RA_0RB1LG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
