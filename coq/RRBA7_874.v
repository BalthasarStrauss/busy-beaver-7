(* RRBA7_874.v — 30 machine-checked BB(7) RRBA proofs (shard 874) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_874_00 : ~halts (TM_from_str "1RB1RG_1LC1LE_0RA0RD_1LB1RD_0LF0LB_1LA0LC_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_01 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0LD_0RE1LB_1RF---_1LG1RE_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_02 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LE_0RE1RC_0LF0RA_1LC0LG_1RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_03 : ~halts (TM_from_str "1RB---_1LC0LD_0RD0LB_0RE1LE_1RF0RC_1RG1RE_0LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_04 : ~halts (TM_from_str "1RB---_1LC1RD_0RG0LD_1RA1LE_0LF1LC_1LC0RC_1RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_05 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RB_1RG0LE_0RG1LF_1LD0LB_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_06 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_1LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_07 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RD0RD_0RE1LA_1LD1RE_1LG1LD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_08 : ~halts (TM_from_str "1RB0LC_0LC1RA_0RD1LD_0LE1LG_0LF---_1RG0RG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_09 : ~halts (TM_from_str "1RB0LC_0RC1RD_0LD0RG_1LE---_1LF0LE_0LA0LA_1RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_10 : ~halts (TM_from_str "1RB0LD_0LC---_1LD0RD_0RE0LG_0LF1RF_1RC0RA_0LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_11 : ~halts (TM_from_str "1RB0LD_0RC1LF_1LD1RC_0LE1LA_1RG0RB_---1LB_0RG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0LF_1LF1LE_0LG1LA_1RC1RF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_13 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RF_1RC0LA_0RE1LD_1RC1RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_14 : ~halts (TM_from_str "1RB0LF_0LC1RC_0RE1LD_1LA0RB_1LB1RD_0LG---_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_15 : ~halts (TM_from_str "1RB0LF_0LC1RG_---1LD_1RE0LE_0RE1LA_0LD1LG_1LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_16 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD1RA_0LG1LE_0RC0RF_---1LD_0LB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_17 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_1RA1LC_1RA0RB_0LG1LB_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_18 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RA0LE_0LF1LG_1LB0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_19 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE0RC_1LF---_0LC0LE_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LG0LD_1LA1LE_0RA0LF_1RA0LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_21 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC0LD_0LE1LG_1RF1LE_1LA0RA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_22 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LB1LD_1LE0LA_1RE1LB_1RD1RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_23 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE1LD_1LC0LG_1RB0RE_0LB0LC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_24 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LD0LC_1LE1LG_0RA---_0RB1RF_0RG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_25 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LD_1LE1LG_1LF0RE_1LA0RA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_26 : ~halts (TM_from_str "1RB0RF_1RC0RF_0RD1RA_0LE---_1LF0LF_0RB0LG_0LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_27 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LD0LA_1RG1LE_1RE0LF_1LA1LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_28 : ~halts (TM_from_str "1RB1LB_0LC1RD_0LF1LA_1RA0LE_---0RC_0RG1LG_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_874_29 : ~halts (TM_from_str "1RB1LB_1LC0RA_0LA1RD_---1RE_1LA0RF_0RD0RG_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
