(* RRBA7_1887.v — 30 machine-checked BB(7) RRBA proofs (shard 1887) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1887_00 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LE1LD_1RA0LC_1RF0LF_0RE0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_01 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RG_1LE1RF_1RD1LC_0LA0RB_0LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_02 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_0LB1LA_1RF1LF_1RB0RC_0RF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_03 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0RE1LE_0LF1LC_0LG---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_04 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_0LA1LF_0RB0LG_0RA0LB_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RD_0LE---_1RG1LB_0RE1LA_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_06 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RE_1RG1LE_---1LF_1LG0LD_0RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_07 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1LE1LE_1LF0LC_1LA0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_08 : ~halts (TM_from_str "1RB1LA_1RC0LG_1LD0RE_1LF1LC_0LD1RC_1LB0LA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_09 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LB0LE_1RE1RG_0LD1LF_---0LG_0RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_10 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RF_1LC0RE_---0LD_1LG0RG_0RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_11 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_0LA0RD_1LF1LC_0LG0LD_1RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_12 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD1RB_---0LA_0RF0LG_1RG1RE_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_13 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_0LE1LF_0RF0RA_1LG0LB_1RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_14 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1LB0LA_0RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_15 : ~halts (TM_from_str "1RB1RA_1LC1LA_0LG0LD_0RE1LF_0RA1LB_1RE0LC_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_16 : ~halts (TM_from_str "1RB1RA_1LC1LA_1LG0LD_0RE1LF_0RA---_1LA0LC_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_17 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD0LA_0RD1LE_1RF0LB_1RA1RC_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_18 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LE1LD_0LC1LG_0RF1LE_1RA0LE_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_19 : ~halts (TM_from_str "1RB1RG_0RC0LD_0RD---_1LE0RF_0LB1RA_1RD0LG_1LF0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_20 : ~halts (TM_from_str "1RB---_1LC1RF_---0LD_1LE1LF_1RD1LA_1LD0RG_0LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_21 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RF_0LE1LE_1RC1LC_1RB0RG_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_22 : ~halts (TM_from_str "1RB0LB_1RC1RA_1RD0LF_1RE0LF_1LC0RG_0LE1LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_23 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD1RG_1RE1LE_0LF0RB_0RD1LA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_24 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LD0RB_0LE1RA_0LF1LE_1RB1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_25 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1RE0LE_0LA1LF_0LG1LB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_26 : ~halts (TM_from_str "1RB1LC_1LA1LB_1RD0RE_---0RE_1RB1RF_0LG0RC_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_27 : ~halts (TM_from_str "1RB1LG_0LC0LE_0LD1LC_1RD0RA_1RC1LF_1LG---_0RD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_28 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LC0LD_1LE1LF_1RB1LA_1LD0RB_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1887_29 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LD1LD_1RA0LE_0RF0LC_0RB---_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
