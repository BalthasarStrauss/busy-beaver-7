(* RRBA7_3505.v — 30 machine-checked BB(7) RRBA proofs (shard 3505) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3505_00 : ~halts (TM_from_str "1RB---_1LC1LE_0RD1RD_1RF0LB_0LF0LA_1LG0RG_0RC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_01 : ~halts (TM_from_str "1RB---_1LC1RF_1RE0LD_1LE0LE_0LF0RF_0RG1LC_0LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_02 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RE_0LF1LC_0RA0RB_0LE0LG_1LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_03 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD---_0LE1RG_1LA1LE_0LC0RD_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_04 : ~halts (TM_from_str "1RB0LC_1LA0RA_1LD0LA_1RE0LB_1RA0RF_0RG---_1LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_05 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE1RG_1LB0RB_1LE1RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_06 : ~halts (TM_from_str "1RB0LG_1RC0RC_0LD0RF_0RE1LE_1LA1LB_1LG1RC_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_07 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_0RE1LC_1RA1RC_1LB1RG_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_08 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0RA_0LE1LE_1RC1LC_0LC0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_09 : ~halts (TM_from_str "1RB1LC_0LA1LB_1LD0LA_0LE0LG_1LF---_1RG0RD_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_10 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LA1LD_0RB1LC_---1RF_0RG1RB_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_11 : ~halts (TM_from_str "1RB1LD_0LC0LA_1LA1LC_0RE0LB_1RB1RF_0RE1RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_12 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD0RG_1RE1RF_1LA0LF_0LA0LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_13 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LF1LA_1LE0RB_1LC1LD_1LA0LE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_14 : ~halts (TM_from_str "1RB1LG_1LC1LF_1RE1LD_1LB0RE_0RA1RF_0LA0RD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_15 : ~halts (TM_from_str "1RB1RC_0RC1RG_0RD0LF_1RE1RG_1LC0RF_1LA0LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_16 : ~halts (TM_from_str "1RB1RD_0RC---_0LD1RF_0LE1RA_1LF1LE_1LG0RC_0LA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_17 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RA0LB_0RB---_0LF1RG_1RC1LE_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_18 : ~halts (TM_from_str "1RB1RE_1LC---_0LD0LC_1RD0RE_1LC1RF_1RG0RA_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_19 : ~halts (TM_from_str "1RB1RE_1LC1RA_---1LD_0RE0LB_0RA0LF_0LD1LG_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_20 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD1RA_1LB1LE_0RF0RB_0RB1RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_21 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LE0RD_1RA0LB_0RA1LD_1RG0RA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_22 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD0RA_1LE---_0RB1LF_1RA0LE_0LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_23 : ~halts (TM_from_str "1RB---_0LC1LC_1LE1RD_0RE1RA_1RF0LG_0LB0RC_0LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_24 : ~halts (TM_from_str "1RB---_1LC0LG_1RG0RD_1RF1RE_1RD1RC_1LF0LB_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_25 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD1RB_1LD0LE_0LF1LF_1RF0RA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_26 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RA0RF_1LC---_1RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_27 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF0LE_0RA0RD_0LB1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_28 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF0LE_0RA0RD_1LA1LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3505_29 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LA1RC_0LG0LE_0LF1LA_1RA0LG_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
