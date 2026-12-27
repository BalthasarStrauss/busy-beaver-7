(* RRBA7_2539.v — 30 machine-checked BB(7) RRBA proofs (shard 2539) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2539_00 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RA_1LE0LB_1RG0LF_1LC0LG_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_01 : ~halts (TM_from_str "1RB0LE_0RC0LE_1LD0RA_0LA1RF_1LA1LD_0RA0RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_02 : ~halts (TM_from_str "1RB0LG_0LC0LB_1RD1RC_1LE0RD_1LA1LF_0RC0LF_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_03 : ~halts (TM_from_str "1RB0RC_0LC1RG_1RD1LB_0LE1LD_0LC1RF_0RA---_0RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_04 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LD---_1LE1LA_1RF1LG_1RG0RF_0LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_05 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD0RC_0LE0LF_1RC1LD_---1LG_1LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_06 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_0RB0RE_0LF1RA_1LG0RF_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_07 : ~halts (TM_from_str "1RB1RG_1LC1RD_1LD0LC_0RB0RE_---1LF_0RG0LA_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_08 : ~halts (TM_from_str "1RB---_0LC1RE_0LA1LD_0RB0LF_1LF0RC_1LG1LE_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_09 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0RC_0RE1RA_1LF0LG_1LE1RF_1LC0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_10 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0RB_1LE0RE_0LF0LG_0LE1RA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_11 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD1RC_1RA0LF_0RF1LA_1RG---_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_12 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LA1LD_1RE1LB_0LE1RF_1RC0RE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_13 : ~halts (TM_from_str "1RB1RB_1RC0RF_0RD0RG_1RE---_1LF0LG_1RA1LE_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_14 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LB_1LA0LF_---0RF_0RG0LC_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_15 : ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1LE0RG_1LG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_16 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LC0LA_0RG1RE_1LF1LA_1LG0LE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_17 : ~halts (TM_from_str "1RB0LF_0LB1LC_0LD0RD_1RD1RE_1LF1RA_---1LG_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_18 : ~halts (TM_from_str "1RB0LG_1LC0LB_1LE1LD_1LA1LD_0RF1LC_0RC0RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_19 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_1LE0RG_0LC---_1RA0LG_0RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_20 : ~halts (TM_from_str "1RB0RB_1LC0RG_---0RD_1RA0LE_1LF0LD_1LA1LD_1RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_21 : ~halts (TM_from_str "1RB0RC_0LC0RA_0RD1LB_1LE0RE_0LF0RG_1RC0LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_22 : ~halts (TM_from_str "1RB0RC_0LC1LE_0RD1RD_0LE1RA_---1LF_0LG1LG_1LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_23 : ~halts (TM_from_str "1RB0RF_1RC1RE_0RD0LD_1LE0LF_1RF---_0LG1LD_0RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1LE0LC_1LB---_0RA1RG_1RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_25 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0RC_1RA1LE_0LG1LF_1RC0RD_1RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_26 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD1RB_1LE0LF_1LF---_0LG1LC_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_27 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RD1LB_0RA0RE_0LC0LF_1LG---_0LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_28 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RD1LD_0RD0RE_1RA0LF_1LE1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2539_29 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA1RC_---1RE_0LF1RB_0LD1LG_1LB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
