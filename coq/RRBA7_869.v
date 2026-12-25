(* RRBA7_869.v — 30 machine-checked BB(7) RRBA proofs (shard 869) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_869_00 : ~halts (TM_from_str "1RB1RD_0RC1LD_1LD1RC_0LE1LF_---0RB_0LA0LG_1LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_01 : ~halts (TM_from_str "1RB1RE_1LC0RE_1LD1LB_0RA0LF_0LC0LD_1RA1LG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_02 : ~halts (TM_from_str "1RB1RF_1LC0RF_---1LD_1LE1LG_0RA0RB_1LD1RA_0LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_03 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0LF_1RE1RB_1LF---_0RA0LB_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_04 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LD_0LE0RG_0LF1LF_1LC0RG_1RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_05 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LB1RA_1RE---_1RF0LA_1LA0LC_0RG1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LE1LD_0LB1LG_1RA1LA_0RA1LB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_07 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0LC_0RE0LA_0RA0RB_1RA0LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_08 : ~halts (TM_from_str "1RB1LD_1LC0RC_0RD1RB_1LE0LG_1LF1LA_0LA1LE_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_09 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LF1LD_0RB0LA_0LG1LC_0RG---_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_10 : ~halts (TM_from_str "1RB1LG_0LC0RF_0RB1LD_0LE0LE_1LC1LA_1LE1RA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_1LE1LG_0LC0LE_0RG---_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_12 : ~halts (TM_from_str "1RB---_0LC1RE_1LD1RD_1RE0LF_1LF0RB_1LG1LE_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_13 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RF0LD_1RE0LG_1RA1RA_1RD1RC_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_14 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_0LF1LC_0RA---_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_15 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE1LE_1LA1RA_0RC1LG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_16 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD1RG_1RE0LA_1LA1RB_0RF1LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_17 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD1RA_1LE0RC_0RG0LA_---1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_18 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD1LA_1LF1RE_0LF1RB_1RE1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_19 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LE_1LE0RB_1LF1LD_1RE0LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_20 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LF_0RE---_1LF0RB_1LG1LE_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_21 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD---_1RA0LE_0RF1LD_1LG0RA_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_22 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1RG_0LD1LA_0RF1LA_1RF0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_23 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD1RA_0LG0LA_0RF1LD_1RG---_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_24 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RG_1LE1RC_1LA1RA_---1LC_1LA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_25 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD1RB_1RE1LF_1LA0RB_---1LA_0RB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_26 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0RA_1LA0LC_0LG0LF_---0RC_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_27 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0RA_1LE0RB_1LA1LE_1RG0LB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_28 : ~halts (TM_from_str "1RB1RE_0LB1RC_1LD0RF_0RF1LE_1RA0LD_1RG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_869_29 : ~halts (TM_from_str "1RB---_0LC1RE_1LD0LB_1RC0LF_1LF0RB_1LG1LE_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
