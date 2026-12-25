(* RRBA7_871.v — 30 machine-checked BB(7) RRBA proofs (shard 871) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_871_00 : ~halts (TM_from_str "1RB---_0RC1LG_0RD0RC_0RE1RA_1LE0LF_1LC0LF_1LF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RE0LD_0RE0LF_0LF0RA_1LC1RC_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LF0LA_0RA1RB_1LG---_1LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_03 : ~halts (TM_from_str "1RB0LC_1RC0RB_1RD1RG_1LE0LD_---1LF_1LA0LF_1RB1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RC0RB_1LE1RD_1LF1LA_1LG1LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_05 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LC_1LA0LG_0RB1LA_1LE0LE_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_06 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0LA_1RG0RE_1LA0RE_---1LG_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_07 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD1LC_0RE0LD_0LF1RE_1LD0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_08 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LA0LF_0RA0LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_09 : ~halts (TM_from_str "1RB1RE_1LC1RA_1LE0LD_0RB1LG_1RA0LF_---0RD_1RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_10 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LD0LC_0RE0RF_1LC1RD_1LG1RA_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_11 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LC0LD_0LE0LE_1LF1LE_1LA0RB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_12 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0RD_1LF0RE_0LB1RD_1LG1LD_0RE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_13 : ~halts (TM_from_str "1RB---_1LC0RE_1LF0LD_0RD0RE_1LC1RE_1LG0LC_1LA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_14 : ~halts (TM_from_str "1RB0LB_1LC0RA_0LD0LC_0LE0LG_1LF1RF_1RG---_0RB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_15 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RG1LD_1LE1LA_0LF0RB_1LG---_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_16 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_0RG1LB_1LF---_0RG0LC_1RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_17 : ~halts (TM_from_str "1RB0LF_1RC1RF_0LD1RB_0LE1LE_1RE0RA_1RG---_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_18 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RF0LD_1LE0RA_1RF1LB_---1RA_0LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_19 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LD0LC_1RA0LE_0RF0LG_0RB---_1LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_20 : ~halts (TM_from_str "1RB0RC_0RC1LG_0RD0LB_1LE1RD_1LC1LF_0LA0LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_21 : ~halts (TM_from_str "1RB0RD_0RC1LF_0LD1RC_1RE1RA_1RF---_1LG1LB_0RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_22 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LA_1LC1LE_1RG0LF_0RB1LB_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_23 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RC0LD_0RC0LE_1LF1LD_1LG---_1RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_24 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_0RB0RE_1LF1RA_---1LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_25 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_1LC0LE_1RF1LD_1RB0RG_0LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_26 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_0RE---_0LG0RF_1LG0RB_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_27 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF1LE_1RF0LB_---0LG_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_28 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0RG_1RA0LE_0LF0RA_0RD1LE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_871_29 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RE1LA_1LD1RF_---0RB_0LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
