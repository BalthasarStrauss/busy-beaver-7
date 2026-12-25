(* RRBA7_127.v — 30 machine-checked BB(7) RRBA proofs (shard 127) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_127_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_0LE1LF_1LA0RA_1LB0LG_1RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_01 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RA0LD_0RD1LE_1LB0LC_1LG0RF_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_02 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RC_1LF1LE_---0LA_0LD1LB_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_03 : ~halts (TM_from_str "1RB1RC_1RC1LE_0LD1RF_---1LE_1LG0RC_1LD1RB_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_04 : ~halts (TM_from_str "1RB1RD_0RC0LE_1RD1RC_1LB1LG_0RE1LF_1LD0LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_05 : ~halts (TM_from_str "1RB1RD_1LC1RE_---0LD_0RA1LE_0LF0LB_1RA0LG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_06 : ~halts (TM_from_str "1RB1RE_0LC0LA_0LG1LD_1LE0LB_0RF0RE_1LB1RF_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_07 : ~halts (TM_from_str "1RB1RF_1LC1RB_---1LD_1RE0LB_1LB1RA_0RE0LG_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_08 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LD0LC_0RB0RE_0RF1LE_1LG1RA_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_09 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0LE_0LE0RA_1LF0LE_0RA0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_10 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LG0LD_1LE0RC_0RB---_1RA0RB_0LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_11 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LE_1LC0RA_1LF1LC_1RB0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_12 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1LE_1RA0LE_0RG0LF_1LA---_1RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1LD_1LE0LF_1LA0RE_0LG0LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RB_0LF1LE_0RF0LA_0LA0RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_15 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RG_1LB1RB_0RB1LF_0LA0LF_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_16 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LD1LA_0LC1RE_---1LF_1RF0LG_1RF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_17 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD---_1LE0LG_1LC1LA_1RG0LE_0RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LA1LE_1LC1LG_0LC0RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_19 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LC1RD_0RA0LE_0RB1LF_0LA---_1LE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_20 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LF_0LE0LD_0RF0LB_0RB0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_21 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LE0RD_1RC1RF_0RA0LB_0LB0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_22 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RA1LD_0LE0LA_1LA1LG_1RA0LD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_23 : ~halts (TM_from_str "1RB0RA_0RC0RB_1LC1RD_0LA0LE_1LF1LE_0LG---_1LD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_24 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LE0LD_1LB1LF_1LA1LB_---0LG_1LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_25 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LE1RC_0LA1LF_1LG1LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_26 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LG0LD_1RE---_1LB0RF_0LB0RE_1LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_27 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD0LB_1LE0RD_1LF1LC_0LE0LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_28 : ~halts (TM_from_str "1RB0RC_0RC1LG_1RD0LB_1LE0RD_1LF1LC_0LE0LA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_127_29 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LE1RD_0LA0RB_0LF1LD_0LG---_0RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
