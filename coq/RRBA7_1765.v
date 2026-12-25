(* RRBA7_1765.v — 30 machine-checked BB(7) RRBA proofs (shard 1765) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1765_00 : ~halts (TM_from_str "1RB1RF_1LC1RC_0LG0RD_1LE1RD_---0RA_1LG1RB_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_01 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_1LE1LA_0LC0RF_0RA0LG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_02 : ~halts (TM_from_str "1RB0LG_0RC0LE_0RD0RB_1LA0RG_---0LF_1LG0LB_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_03 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_1LB0LF_0RE1LG_1RD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_04 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RF0LD_1LE1RE_1RF0LC_0LD0RA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_05 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RC_1LA0LE_0RF1LB_1RG0RB_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_06 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LE0RD_0RB1LA_1LD0LE_---0RG_1LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_07 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RF_0RB1LE_1RF0LF_0RG0LA_0LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_08 : ~halts (TM_from_str "1RB0LG_1RC0LF_1RD1RA_1RE---_1LB0RE_0RB0LB_1RB1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_09 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RE0LD_1LC1LG_1LA0RF_1LD1RE_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_10 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD1LA_1LE0RE_0RA1LB_0LD0LF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_11 : ~halts (TM_from_str "1RB0LE_1RC1LC_0RD0RA_0RE0RC_1LF---_1LB1LG_0LB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_12 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LA_1LF0LE_---1LA_1RB0RF_0RA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_13 : ~halts (TM_from_str "1RB0RB_1RC0LA_1LD0RB_---1LE_0LG1LF_0RA0LF_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_14 : ~halts (TM_from_str "1RB0RF_0LC0LG_0RA1LD_0LE0LB_0LF0LC_1RC1LC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_15 : ~halts (TM_from_str "1RB1LA_1LC0RB_1RE0LD_1LB0LF_1RA1RE_---0LG_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_16 : ~halts (TM_from_str "1RB1LB_0RC---_0RD0RF_1RE0LG_1LF0LE_0RC0LD_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_17 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RA1RE_0LF0RG_---1LC_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_18 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF0RE_0LB0LD_0RC0RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_19 : ~halts (TM_from_str "1RB1LD_1LC0RB_1LG1LD_1LE0RF_1RD0RE_---1RC_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RC_1LE0LF_0LA---_1LA1LG_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_21 : ~halts (TM_from_str "1RB1RD_0RC1LC_1RD1LG_1LE0RB_---0LF_0LB0LA_1LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_22 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_0LB0LC_0RF1RB_1RG---_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_23 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RB_0LE0RE_0LG0LF_1LD0RF_0RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_24 : ~halts (TM_from_str "1RB---_0RC1RD_0RD0LF_0LE0RA_1RF0LG_1LE0RB_0LC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_25 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LA0LE_1LB1LF_1LE0LG_0LF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_26 : ~halts (TM_from_str "1RB0LC_0RC1LF_0RD0LB_1RE1RD_1LC1LE_1LG0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_27 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD1LF_1LE1LD_1RB0LF_0RB1LC_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_28 : ~halts (TM_from_str "1RB0LE_0RC1LF_1LD1LF_1RE---_0RB1LA_0RG1LC_1RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1765_29 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LF0RB_1LE0RF_0LG1LF_1LA1RD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
