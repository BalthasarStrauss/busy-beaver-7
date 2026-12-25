(* RRBA7_827.v — 30 machine-checked BB(7) RRBA proofs (shard 827) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_827_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LA1LD_1RA0LF_1RA1RD_---0LG_0RB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_01 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LA0RC_1RE1LE_1LC0LF_1LG0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_02 : ~halts (TM_from_str "1RB0RD_0RC1LB_1LD0LF_0RE1LC_1LD1RE_0LA1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_03 : ~halts (TM_from_str "1RB0RF_0RC0LD_0RD0RG_0RE1RA_1LE0LF_1LC0LF_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LB0LD_1LA---_1LD1RB_0LG1LG_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_05 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RC_1LB1RG_0RF1LF_1RC0LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_06 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LE0RD_1LC---_1RF0LG_0RC1RA_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LD_0RE1LF_0RB1RA_0LA0LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_08 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LG0LD_0LE0LF_1RA---_0RE0LG_0RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RB_1LF1LB_------") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_10 : ~halts (TM_from_str "1RB0RE_0RC1LD_1RD0RD_0LA0RF_1LF---_0LG0LE_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_11 : ~halts (TM_from_str "1RB1LG_0RC0LB_1RD0LF_1RE1RC_1LC0RB_---1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_12 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RD0LB_1LF0LE_1LD0LF_0RC0RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_13 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LA_1LE1RD_1LB1LF_0LC0LE_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_14 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LE_1LE1LG_1LF1LA_0RB0RF_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_15 : ~halts (TM_from_str "1RB0LE_0RC0RG_0LD0RA_1LA---_1LF1LB_1RA1LD_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_16 : ~halts (TM_from_str "1RB0LF_1LC---_1LF0RD_1LB1RE_0LA0RG_1LE1LB_1RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_17 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RB_0RB1LA_1LA---_1LG0LD_1RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_18 : ~halts (TM_from_str "1RB0RA_0RC0RB_0RD0LA_1LD0LE_1RB0LF_1LG1LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_19 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LB_1RE1RC_1LA1LB_---1LG_0LB0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_20 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LB_1RB0LE_1LG1RC_1RG1RA_1LD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_21 : ~halts (TM_from_str "1RB---_1LC1LE_1LA1RD_1LG0LB_1RF0LG_1RD0RF_0RE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_22 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_0RG0LE_1LD0LF_1RA0LD_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_23 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RD_1LE0RE_1RG1LF_0LA1RA_0RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_24 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD---_1LA0RG_1LF0RE_1RD0LD_1RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_25 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LC1LD_1RB0LF_0RB1LE_1LA0LG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_26 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LA0LD_1LE1LG_1LF---_0LC0LE_0LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_27 : ~halts (TM_from_str "1RB1LE_0RC1RE_1LD0RA_0LE0LF_1RA1LD_0RB0LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_28 : ~halts (TM_from_str "1RB1LF_0RC1LD_1LA1RC_---0RE_1RD1RC_1LC1LG_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_827_29 : ~halts (TM_from_str "1RB1LG_0LC0LA_---0RD_1LE1RD_1LF1LB_1RC0RC_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
