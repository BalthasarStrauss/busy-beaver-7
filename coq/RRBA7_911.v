(* RRBA7_911.v — 30 machine-checked BB(7) RRBA proofs (shard 911) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_911_00 : ~halts (TM_from_str "1RB1LF_0LC1RE_---1LD_0LE1LF_1RA0RA_0LG0RG_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_01 : ~halts (TM_from_str "1RB---_0LC0LF_1RG0RD_0RE0LG_1LF1RE_1LD1LB_0RG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_02 : ~halts (TM_from_str "1RB---_0LC0RD_1LD1LB_1LE0RG_1LF0RB_1LA1LD_1RF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_03 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RG_1RC1RE_1RD0LF_0RA1LE_1LG1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_04 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RB1LD_0LE0LA_0RF0RC_0RB---_1LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_05 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE0LA_1LA1RA_0RC1LG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_06 : ~halts (TM_from_str "1RB0LG_0RC1RA_0LD1RD_1LE0RB_---1LF_1LB1RF_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_07 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LC1LD_---0LE_1LF1RG_1RE0LB_1LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_08 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LB0LE_0LA1LF_0LG0RB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_09 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0RD_---0RB_1LA1RG_0LG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_10 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LB1RC_1LC0LE_0LG1RF_1LF0LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_11 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1LD1RF_---0RA_1LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE1LD_1RB1LB_0LF1RB_1RD1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_13 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RG1LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_14 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0LG_1RG0LE_0RG1LF_0LA0LB_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_15 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0RD_0LE0RG_1RA1LB_0RC0RG_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_16 : ~halts (TM_from_str "1RB0LC_1LC0RF_0LD1RD_1RA1LE_1LA0LB_1RG---_0LD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_17 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_0RB1LE_1LG0LF_0RE0LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_18 : ~halts (TM_from_str "1RB0RB_1LC1RG_---0LD_1LE1LG_0LF1LA_0RA1LC_1LD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_19 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1LB_1RA0LD_---0LA_0LG1RB_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_20 : ~halts (TM_from_str "1RB1LB_0RC1LC_1LC0RD_1RF1LE_0LF---_1LG0RB_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_21 : ~halts (TM_from_str "1RB1LB_1LC0RA_0LD0LB_1RD0RE_1RA0RF_---1RG_0LA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_22 : ~halts (TM_from_str "1RB1LE_0RC0RA_1RD0LF_1LA0RE_1RC1LD_---1LG_0RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_23 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0LG_1LC0LF_1LC0LA_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_24 : ~halts (TM_from_str "1RB1RB_1LC1RB_1RF1LD_1LA1LE_1LG0LC_0RB0RE_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_25 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD1LG_1LE1RD_---1LF_0RA0LC_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_26 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD1RA_1LB1LE_0RA0RB_0RG---_0RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_27 : ~halts (TM_from_str "1RB---_0LB1RC_1LD0RG_1LE1LC_1LF1LA_0RC0LD_0LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_28 : ~halts (TM_from_str "1RB0LG_0LC1RF_1LC0LD_1LE1LF_1RB1LA_1LD0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_911_29 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1LA_0LC1RE_0RF0RB_1LA---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
