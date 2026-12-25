(* RRBA7_717.v — 30 machine-checked BB(7) RRBA proofs (shard 717) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_717_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RD_1LA0LB_0LD1RA_0RA1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_01 : ~halts (TM_from_str "1RB0LF_0RC0RC_1RD1RC_1LE1LA_0RD1LD_0LG0LD_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RD_0RB1LA_1LD0RE_1LE0LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LA1LA_1RC1RG_1LB1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RF1LD_1LE1LA_1LC0LC_---0RB_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_05 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RF0LE_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_06 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1LF_1LE0RG_1RA1LC_---1LE_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_07 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LB0LE_0LA1LF_0LG1LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_08 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1RC0LE_0LA1LF_1LG1LB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_09 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RF1RD_0LE1LB_0RE1RA_---1RG_1RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_10 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_1LG0LF_0RC0LA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_11 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_1LG0LF_1RG0LA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_12 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1RA_0RB0LE_0LG1LA_0RB---_1LD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_13 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_0LA1LF_0RC1LG_0LB0LE_1RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA0LD_1LE0LF_1RB1LF_0LC0RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_15 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RA0LD_1RC0LG_0RF---_0LD1LG_0RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_16 : ~halts (TM_from_str "1RB0RF_0RC1LF_0RD1RD_1LD0LE_1LF0RG_1LB1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_17 : ~halts (TM_from_str "1RB0RF_1LC0LG_0RA1LD_1LE0LC_0LB---_1RA0RA_1LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1LA1LE_1LF0LC_1LA0RF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_19 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD0LE_1LF1LC_1RE0RA_0LG1LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_20 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD0LE_1LB1RD_0LA1LF_1LG1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_21 : ~halts (TM_from_str "1RB0RG_1LC0LD_---1LD_1RE1LE_0RF0LB_1RG1RA_1LF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_22 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0RC_1RA1LE_0LG1LF_0RF0LG_1RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_23 : ~halts (TM_from_str "1RB1LB_0RC1LD_0LD1RE_0RE1LF_1LD1RC_1LG0LA_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_24 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_1RG1RE_0RC1RB_1LG---_0LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_25 : ~halts (TM_from_str "1RB1LC_1RC---_1LA1LD_1RE0LG_1RC1RF_1RD0RE_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_26 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_0LG0LC_0RF1LF_---0RB_0LB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_27 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LG_1RE1RF_1LA1LC_1RC0RD_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_28 : ~halts (TM_from_str "1RB1LE_1LC0RA_1RA0RD_1RF1LB_0LA0LC_---0RG_1RC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_717_29 : ~halts (TM_from_str "1RB1LF_1RC0RC_0RD1RG_1LE1RC_0LA0LE_0LE0RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
