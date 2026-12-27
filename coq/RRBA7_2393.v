(* RRBA7_2393.v — 30 machine-checked BB(7) RRBA proofs (shard 2393) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2393_00 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RE_1RG0LE_1LE1RF_0RD1LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RG_0LE0RB_1LA1LB_0RC0RD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_02 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD1RA_0LA1RE_0RG0RC_0RB0LE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_03 : ~halts (TM_from_str "1RB0LG_0RC1LE_0RD0RE_1LA0RF_0LA1LF_0LE0LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_04 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD---_1RE1LG_1LF0RG_0RC0LF_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_05 : ~halts (TM_from_str "1RB0RC_0LC0RD_0LF0LD_1RE---_1RF1LF_1LG0RA_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LE1LD_0LB1LA_1RA1LA_0RG1LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_07 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1LB_1LE0LG_0RB---_0LC1RB_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_08 : ~halts (TM_from_str "1RB0RE_0RC0RG_1RD---_1LE0LG_1RF1LD_1RA1LB_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_09 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_0RE1LC_1RA1RC_1LB1RG_1RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_10 : ~halts (TM_from_str "1RB0RF_1LC0RC_0RG1LD_0LE---_1LF0LF_1LA0LB_1RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_11 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RA_0LE1LE_1RC1LC_0LC0LA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_12 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0RA_0LE1LE_1RC1LC_0LC0LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_13 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD1LG_0LA1LB_---0RA_0LC0RB_1LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1LE1RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_15 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LA0LG_0RC0RE_1LF0RB_1LD---_0LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_16 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LD_0RC1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_17 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD0RG_0LA1LE_0LC1LF_0LG---_0RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_18 : ~halts (TM_from_str "1RB1LC_1LA1RC_0LD0RB_0LE1RE_0RF---_1RG0LG_0LG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_19 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD0LG_0RE0RA_0RB---_1LC1RD_1RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_20 : ~halts (TM_from_str "1RB1LD_0RC1LA_1LA0RE_0LA1LC_0LC1RF_1LD0RG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_21 : ~halts (TM_from_str "1RB1LD_1RC---_1RD0RC_0LE0LF_0RG0LA_0LB1LE_1RF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_22 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LA_0LF1LE_1LC0RF_1RA0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_23 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD1LB_1RC0RA_0LF0LD_1RA1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_24 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RF_1LE1RB_0RF0LB_1RG1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_25 : ~halts (TM_from_str "1RB1LE_1RC0LB_1LD0RE_1LF1LC_0LF1RC_0LA1LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_26 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0LD_1LB1LE_0LB0LF_0RF0LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_27 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1LF_---0LE_1LC1LF_0LG0RA_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_28 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD0LE_1RA0LE_0RA1LF_0LB0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2393_29 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RF_1RG0LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
