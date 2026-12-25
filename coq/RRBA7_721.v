(* RRBA7_721.v — 30 machine-checked BB(7) RRBA proofs (shard 721) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_721_00 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD1RG_---0LE_0LA0LF_1LE0RB_0RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_01 : ~halts (TM_from_str "1RB1LC_1LA1RA_1LD0RF_0LE0RF_0LB---_1LE0RG_0LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_02 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LD1LA_0LC1RA_---1LF_1RF0RG_0RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_03 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0RA_1RC0LE_0LA1RF_0RD0RB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_04 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0LE_1RA0LE_0RA1LF_0LG0LD_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_05 : ~halts (TM_from_str "1RB1RF_0LC1RA_0LD1LD_1RD0RE_1RA0LF_0RG---_1LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_06 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD0RA_0LB---_1LF0RB_1LB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_07 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0RB_0LE1RC_1LF1LB_0LG1LG_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_08 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_0LE1LF_0RC---_0LG1LA_1RC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_09 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD1RF_1LB1LA_1RA0LG_1LA1RA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_10 : ~halts (TM_from_str "1RB0LG_0RC1LD_1LB1RC_1LE0LF_---1LC_0LA1LA_0RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_11 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1RB_1LE1LA_0LC1LF_1RF0RC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_12 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RF_1RE---_0LF0RB_1LG0LA_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_13 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RG_0LE1LF_1LG1LD_---0RE_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_14 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LF1RD_1RE0LA_1RC0RF_0RB0LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_15 : ~halts (TM_from_str "1RB0RE_1RC1RG_1RD---_1LA0LB_1RG1RF_1RE1RA_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_16 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RA0LD_1RA0LE_1RC0LF_0RF1RB_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_17 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA0RE_1LB0RC_1LA1RF_0LB1RG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_18 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD---_1LE1RE_0RA1LF_1RG0LE_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_19 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LE0LD_0RB0RF_1LA0RD_1RB0LC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_20 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB0RE_1LF1LB_0RF---_1RG0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_21 : ~halts (TM_from_str "1RB1RD_0RC1LF_1LD1RG_1RE1RF_0LB1LB_1RA0LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_22 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LD---_1RA0LE_0LE1LF_0RB1LA_0RD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_23 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD0LE_1LC0RG_1LF1LC_1RA0RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_24 : ~halts (TM_from_str "1RB0LB_0RC0LE_0RD1RD_0RE1RC_1RF1LG_1LB---_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_25 : ~halts (TM_from_str "1RB0LD_1LC0RG_0LF1LD_0LE0RE_1RC1LB_---0RA_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_26 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LD1LG_1RE---_1LC0RF_0LA1RA_1LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_27 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RE1RA_1LA0RE_0LF1RD_0LG1LA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_28 : ~halts (TM_from_str "1RB1RD_0LC1RF_0RF1LD_1RA0LE_0RB1RB_1LC1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_721_29 : ~halts (TM_from_str "1RB---_0LC1RG_1LD0LB_0RD0LE_1LF1LG_1RE1LA_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
