(* RRBA7_1886.v — 30 machine-checked BB(7) RRBA proofs (shard 1886) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1886_00 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_1RC1LE_0LA0LF_1LG1LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_01 : ~halts (TM_from_str "1RB0RF_0LC0RG_0RA1LD_0LE0LB_0LF0RF_1RC1LC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_02 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LB1LD_1LE0LA_1RA1LB_1RD0RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_03 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD1LB_1LA0LF_---0RF_0RG0LC_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_04 : ~halts (TM_from_str "1RB1LB_0RC0RB_1LD0RF_0LE---_1LF1RA_1LA0LG_0LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_05 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RA_0LB0RF_0LF0LG_0LA0LB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_06 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RD1RC_1LA0RC_0LG0LF_0RG0LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_07 : ~halts (TM_from_str "1RB1LE_1RC1RG_1LD0RF_---0LA_0LB0LG_0LA0RB_0LF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_08 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RA_1LE0RB_0LA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_09 : ~halts (TM_from_str "1RB1RE_1LC1RC_0LF1RD_1RG1LE_0LF0LE_0LD0RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_10 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LC_1LE0LD_0RF1LC_1LG0RE_0RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_11 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD1LB_1LA0LF_---0RF_0RG0LC_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_12 : ~halts (TM_from_str "1RB---_1LC0LD_0RF0RD_0LA1LE_1RF1LB_0RG0RF_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_13 : ~halts (TM_from_str "1RB---_1LC0RC_0RE0LD_0LB1LD_0LF1RF_1RB0RG_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_14 : ~halts (TM_from_str "1RB---_1LC0RE_1RD0LB_1LF1RA_1RF1LC_1LG0RG_1RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_15 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0LD1RE_0RF---_0LF0LG_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_16 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RE_1LB1LE_0LF0RE_0RB---_0LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_17 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD0LC_0RE1LA_0RA1RG_0LC0RD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_18 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RC_0LA1LC_0LG1LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_19 : ~halts (TM_from_str "1RB0RD_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LG0LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_20 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LD1LB_1RE1LF_0RA0RC_1RG0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_21 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD1LC_0RA0LE_0LC1LD_0RG---_1RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RA0LD_1LE1LG_1LF---_1LA0RA_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_23 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LD0LC_1LE1LG_0RA---_0RB1RF_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_24 : ~halts (TM_from_str "1RB1LB_0LC1LE_1RD0RD_0RE1LA_1LF0LD_0RG---_1LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_25 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD1LB_1LE0LG_0RB---_0LC1RB_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_26 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1LF_1RE0LC_1LA1RE_1LG1LA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_27 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RD1LB_1LE1RE_1RG1RB_0LA0LD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_28 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LB_1LE0LC_1RF1LA_1LD0RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1886_29 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RA0LD_0RE1LC_1RE0RA_1LG---_1LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
