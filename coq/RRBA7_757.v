(* RRBA7_757.v — 30 machine-checked BB(7) RRBA proofs (shard 757) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_757_00 : ~halts (TM_from_str "1RB0RA_1LC0LE_1LD0LD_1RE---_1LB1LF_1RA0LG_0RF1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_0RE0LD_1RE1LG_1LF1RE_---1LC_0RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_02 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB0RA_0LF1LE_---0LF_1LC1LG_0LD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_03 : ~halts (TM_from_str "1RB0RB_0RC---_1LB1LD_0RE1LF_1LF1RE_1RE1LG_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_04 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RC_0LA1LC_0LG1LE_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_05 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1LA_0LC1RE_0RF0RB_1RC---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LB0LE_0RF0LC_1RG---_1RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_07 : ~halts (TM_from_str "1RB0RF_0LC---_0RA1LD_1LE0LG_1RA1LC_1RE0LF_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_08 : ~halts (TM_from_str "1RB0RF_1RC1RG_0LD1LD_1RE1LE_1LC0RA_0LE0LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_09 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RF_1LE0LD_0RC0LA_0LE1RG_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_10 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD0RA_1RG1RE_---1LF_1LB0LF_0RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_11 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LG1RD_1LA1RD_0RB1LF_0LC0LA_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_12 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_0RE0LA_0RB---_1RA0RE_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_13 : ~halts (TM_from_str "1RB1RC_1LC1LD_0RD0LC_0LE1RA_1LF1RG_0RA0LB_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_14 : ~halts (TM_from_str "1RB1RD_0LC1LC_0RF1LD_1RE0LB_0RB1RA_1LC1RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_15 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LD0RA_0RE0LG_0RF1RE_1LF0LB_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_16 : ~halts (TM_from_str "1RB1RG_0RC1LB_0LD1LF_1LE---_1LF0LC_0RA1LE_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_17 : ~halts (TM_from_str "1RB---_0LC0RD_1LE1LD_1LC0RG_0RF1LA_1LB1RD_0LF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_18 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0RG_1LB0LE_0LG0RA_0RB1LC_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_19 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0RE1RF_0RD1LE_1LG1RB_1LG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_20 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RA1LA_0LG1LE_1LF1LC_0RE---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_21 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RB1LE_1LF1LC_0RE---_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_22 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1RC_0LE1RG_1LA0RD_1LD0LB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_23 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG1LD_1LA0RD_1RB0LD_1LC1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_24 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LE0LD_1LE---_1LF0RA_1LG0LC_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_25 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE1LE_0LB0RA_0LC0LD_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_26 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0LE_1LC0RA_1LA1LC_1RB1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_27 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RB0LD_0LE1RF_1RA1LD_0RC0RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_28 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1LE1LF_1LF---_1LB0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_757_29 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LF_1RG0RF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
