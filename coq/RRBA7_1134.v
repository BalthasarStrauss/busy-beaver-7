(* RRBA7_1134.v — 30 machine-checked BB(7) RRBA proofs (shard 1134) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1134_00 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_1LF1LG_---1RD_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_01 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1LC_0LD0LE_1LA1RC_0RG---_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_02 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RC_0LA1LF_0RF1LG_1RC0LE_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_03 : ~halts (TM_from_str "1RB0RE_0RC1LB_1RD0LF_0LE1RC_1RF1LC_0LA1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_04 : ~halts (TM_from_str "1RB0RG_0RC1LE_0RD1RC_1LA0RF_1LD0LB_1LF0LA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_05 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1LC_1LE0RA_0RE1RF_0RD0LA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_06 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD0LE_0LE0LD_1LF0LC_1RA1LA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_07 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LC0LD_1RG0LE_1LF1RC_0RA0RC_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_08 : ~halts (TM_from_str "1RB0RG_1RC1LG_1LD1RA_0RF0LE_0RB0LD_1RE---_1LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LF_1RE---_1RB1RA_1LF0LG_0RD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_10 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LB1RC_1LC0LE_0LF0RF_1LG0RA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_11 : ~halts (TM_from_str "1RB1LD_0RC1RA_1LD1RF_0LE---_1RG0LF_1LE1LG_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_12 : ~halts (TM_from_str "1RB1LE_0LC1RC_1LD0RD_1LA1RD_1LG1LF_1LC0LA_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_13 : ~halts (TM_from_str "1RB1RA_1LB1LC_1LD1LE_1RD0RA_0RD0LF_0LG0LC_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_14 : ~halts (TM_from_str "1RB1RB_1LC1RD_0LA1LD_1LE0RB_1RD0LF_0LG---_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_15 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LD_1LE1LF_1RB0RA_0LG0LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_16 : ~halts (TM_from_str "1RB1RF_0LC0LG_0LD1LD_1RE1LE_0RA1RA_0RA0LB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_17 : ~halts (TM_from_str "1RB1RF_0RC1RC_1LC0LD_0LE0LG_1RF0RE_1RA---_1RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_18 : ~halts (TM_from_str "1RB1RG_0LC0RB_1LD1RC_0LA0LE_1LF1LG_1LA---_1LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_19 : ~halts (TM_from_str "1RB1RG_0LC1RE_0RB1LD_1RB0LF_1RA0LC_1RC1LC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_20 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD0RA_0LE0LB_1LF0LD_1LB0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_21 : ~halts (TM_from_str "1RB---_0RC0LC_1LD1RE_1LB0LG_0LB1RF_0LF0RA_0RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_22 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RC_1RE1RG_1LB0RD_0LE0LD_0RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_23 : ~halts (TM_from_str "1RB---_1LC0LG_1LE0RD_1LE1RD_0RC1LF_0LA1LB_1RE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_24 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0LG_0RF0LE_1RA1LC_0LE0RA_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_25 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD1LF_1RE1RD_1LC0LD_0LG1LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_26 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0LD_0LE0RD_1LF0RG_0RB1LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_27 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0RB_0RE---_0LG0LF_1RE1RA_0LE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_28 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RA0RF_1LC---_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1134_29 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LC1LB_1RA1RF_1LF1RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
