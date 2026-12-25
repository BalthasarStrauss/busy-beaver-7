(* RRBA7_716.v — 30 machine-checked BB(7) RRBA proofs (shard 716) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_716_00 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LD1RE_1LC1LA_1LB0RF_0RE0LD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_01 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RE_0RC1LA_0RF---_1LA1RA_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_02 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD1RB_0RE0LE_0RA1LA_1RB0LD_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_03 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LC1LD_1LE0RB_1RA0LF_0LG---_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_04 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1LG_1LE0RB_0LD1LF_0LA---_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_05 : ~halts (TM_from_str "1RB0RE_1LC1LG_1LF1LD_0RD0RA_1LB1RE_1RA---_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_06 : ~halts (TM_from_str "1RB0RF_0LC1RA_1LB1LD_1LE0LA_1RA1LG_1RD1RA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LF0LD_1RE0LG_1RA0LD_0RC---_0RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_08 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LC0LD_1RA1LD_0RF1LE_---0RC_0LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_09 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_1LA1LF_1LC0LA_0RG0RF_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_10 : ~halts (TM_from_str "1RB1LE_1LC0LG_---0LD_0RE1LB_1LD1RF_1RE1RA_0LD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_11 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD1LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_12 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_0LC0RA_0LC0RG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_13 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RF_0RF0LC_0RB0LC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_14 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1LE1LA_1RB0LF_0LC0RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_15 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RA0LC_1LG0LE_0LF0RE_0RB0LB_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_16 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LF1LD_0RE1LE_---1LA_0LC1LG_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_17 : ~halts (TM_from_str "1RB1RC_1LA0RF_1RF0LD_---1LE_1RA0LG_1LA0RE_1LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_18 : ~halts (TM_from_str "1RB1RE_0LC0LA_1LG1LD_1LE0LB_0RF0RE_1LB1RF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_19 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RF1LD_1LE1LD_1LB0RF_1RA0RE_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_20 : ~halts (TM_from_str "1RB1RF_1LC0RF_---1LD_1LE1LB_1RF1LF_0LG0RA_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_21 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RE_0LG1LC_1LA0RC_1LD0LA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_22 : ~halts (TM_from_str "1RB---_0LC0RB_1RD0LB_1RE1LG_1RF0RF_1RG0RA_1LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_23 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_0LB0LA_0LD0RF_0RA1RC_0LF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_24 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD1RB_1RG0LE_0RG1LF_1LG0LB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_25 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0LE_---1LE_1RF1LF_0RB1LG_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_26 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RB_1LE1RC_0LA1LC_0LE0RG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_27 : ~halts (TM_from_str "1RB0LD_1LB1RC_0RF0LA_0LE1LC_1RD1RA_0RB0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_28 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0LG1LE_0LF1LC_0RB---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_716_29 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD1LG_1RE0LG_1LF1RB_0RF1LA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
