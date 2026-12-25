(* RRBA7_880.v — 30 machine-checked BB(7) RRBA proofs (shard 880) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_880_00 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RF_1LE1LB_0LA0LB_---1RG_0LA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_01 : ~halts (TM_from_str "1RB1LF_0LC1LF_0RD1LD_1RE0LB_---1RA_1LB0RG_0LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_02 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0LE_1RA0LE_0RA1LF_0LG0LD_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_03 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RE1LC_1RF1LC_0RA0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_04 : ~halts (TM_from_str "1RB1RC_1RC1LF_1RD0LB_1RE1RA_0LC1RG_0RE1LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_05 : ~halts (TM_from_str "1RB1RD_1LC1RA_0RG0LD_0RE0LF_1LA0LD_---1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_06 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB1LF_1LC0LE_1LC0RF_0RA1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_07 : ~halts (TM_from_str "1RB1RE_1RC1RG_0LD---_0RB1LA_1RA0LF_1LA1LD_0RE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_08 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0RA_1LF0LE_0RB0RC_1RA0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_09 : ~halts (TM_from_str "1RB---_1LC0LE_1LE0RD_1LE1RD_1RG1LF_0LA1LB_0RC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_10 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RA_1LE1RD_0LB1LG_1RG0RC_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LA_1RE1LE_1RG0LF_0RA1LE_0RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LA_0LE0RF_1RA0LC_1RE1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_13 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LF1LE_1RF0LB_---0LG_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_0RD---_1LE1LF_1LA1RA_0RG1LA_0RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_15 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_1LA1LG_1RG0LF_0LC0RA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_16 : ~halts (TM_from_str "1RB0LG_0LC1RE_0RF0RD_1LA1LD_1RF1RA_1LC1RC_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_17 : ~halts (TM_from_str "1RB0RA_1LC1RD_0LG0LD_1RA0LE_0RB0LF_0RF1RB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_18 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RC0RA_1LE1RD_1LF1LB_0RD0LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_19 : ~halts (TM_from_str "1RB0RF_1LB0LC_1LD1LG_1RE---_1LC0RF_0LF1RA_1LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_20 : ~halts (TM_from_str "1RB1LA_1LC1RG_0RE1LD_0RE0LF_1LA1RD_---1LC_1RE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_21 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RF_1LE1LE_0LB1LA_---1RG_0LD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_22 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LD1LB_0LE0RG_1RF0RD_1LA1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LB1LE_0LG0LF_0RA0LD_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_24 : ~halts (TM_from_str "1RB1RB_1LC1RF_0RF1LD_1RE0LC_1RA1RD_1RG---_1RB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_25 : ~halts (TM_from_str "1RB1RC_0LA1LF_0RD1RE_1RE---_1LB0RG_1RG0LB_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_26 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RF1RE_0LF0RA_1RE1LC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_27 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF1LD_1RA0LE_0RC1LD_1LD0RA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_28 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LA_1RD0RE_1RF1RG_1RA0LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_880_29 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA0LE_0RB1LF_1LG0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
