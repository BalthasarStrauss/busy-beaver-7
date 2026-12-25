(* RRBA7_714.v — 30 machine-checked BB(7) RRBA proofs (shard 714) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_714_00 : ~halts (TM_from_str "1RB---_1RC1RA_0RD1RD_1LD0LE_1LG1LF_1RG1LC_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LD_1LE0LG_1LF1LA_0RG---_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LA---_0RB1LA_1LG0LE_1RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_03 : ~halts (TM_from_str "1RB0LF_1RC1RB_0RD0RF_1LE1RG_1LA0LB_1LD0RB_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_04 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LB---_1LE0RD_1LG1LA_1RE0LC_0LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_05 : ~halts (TM_from_str "1RB0LG_0RC1RF_1RD---_0LE1RA_0RB1LE_1RD1LA_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_06 : ~halts (TM_from_str "1RB0LG_1LC1RA_---0LD_1RA1LE_1RF0RC_0LA0RE_1RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_07 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LB0LD_1RD1RA_1RF0RG_0RB0LB_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_08 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LE0LD_0LB0RD_1RF0RA_1LF1RA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_09 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LD1LC_1LA1RE_---1RA_1RA0LG_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_10 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RF_0LE1RG_1LD1LA_1LF1LA_1LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_11 : ~halts (TM_from_str "1RB---_1LC0RF_0RD0LC_1LE1RF_0LB0LC_1RG1RA_1RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_12 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0RB_0LF1LE_1LG1LA_1RC1LB_0LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_13 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LA1LF_1RE1RD_1LE1LC_0RB0LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_14 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_1LE1LF_1LD---_0RB1LG_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_15 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB1LD_1LA1RB_1LF1RC_0LD1LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_16 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_1LE1LF_0LC1RB_1RF0RE_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_17 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_1LB0LF_0RF1LG_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_18 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_0LA1LF_0RC1LG_1LE0LE_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_19 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0LF_1LE1RC_0RC1LC_0LA1LG_1LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_20 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LG0LD_1RE0LC_0LF---_1RA0RA_1LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_21 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD1LB_1LA0LF_---0RF_0RG0LC_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_22 : ~halts (TM_from_str "1RB1LF_0LC1RC_---1RD_1LE1RE_1LA0RD_1LG0RB_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_23 : ~halts (TM_from_str "1RB1RA_1RC---_1RD0RG_0LE1LD_0LG1RF_1LG0LG_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_24 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1RG_1LE1LD_0RF0LE_1LE1RA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_25 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD0RG_1LA1RC_---0LF_1LA1RB_1LF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_26 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1LA0LF_1RF0RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_27 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LF1LB_1RA---_1RG0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_28 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RB_1LF0RE_0RC1RF_0LA0LF_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_714_29 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0LD_1LA0LF_0LD1LG_1LB0RA_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
