(* RRBA7_1138.v — 30 machine-checked BB(7) RRBA proofs (shard 1138) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1138_00 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_0RA1RE_0LF1RB_0RA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD0LE_1RG1RC_0RA1RF_0LA---_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_02 : ~halts (TM_from_str "1RB1LD_1LC1RC_0RD1RA_1LF0LE_0RC1LG_0LG---_1LE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_03 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD0RG_1LE1RB_1RF0LB_0RB0LC_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_04 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RG_1LF1LE_1RC1LC_0LA0LB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_05 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RF_1LE1LB_0LA1RC_---1RE_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_06 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD0RA_1LF1LE_0RB0LC_0LG0LF_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_07 : ~halts (TM_from_str "1RB1RD_1LC---_0LD1RA_1LE0RG_0RA1LF_1LD0LB_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_08 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LD0RF_---1LE_1RF1LB_1RA0LG_0RF1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_09 : ~halts (TM_from_str "1RB1RG_1RC0RB_1RD1LD_0LE1LE_1RA0LF_0RA1LD_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_10 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RD_0RE1LA_1RF1LC_0RG0RB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_11 : ~halts (TM_from_str "1RB1LB_0RC0LB_1LC0RD_1RF1LE_0LF---_1LG0RB_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_12 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LA1RB_0RB1RE_0LG0RF_---0RD_0LA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_13 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RA0LD_1RE0LG_1RF1RA_0LE1RD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_14 : ~halts (TM_from_str "1RB0LC_0RC1LB_0LD1LE_1LA---_0RF1LA_1RB1RG_1RF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_15 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB1RF_0RG0LF_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_16 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD1RE_1RD1LE_1LG1RF_---0RB_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_17 : ~halts (TM_from_str "1RB0RC_1LA1LD_1RF1RD_1RE0LE_1RC0LB_0RB1RG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_18 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0LE_1LB0RA_1LA1LC_1RB1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_19 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RE0LD_0LC0LF_1RA1RG_---1LG_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_20 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RE0LD_1LE---_1LF1LA_1LA1LE_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_21 : ~halts (TM_from_str "1RB1LF_1LC1RB_0RE0LD_0RD1RE_1LA0RF_1LG0LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_22 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_1LE0RA_1LF0RA_1RE1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_23 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RB0LD_0RE1LF_1RC---_0LG0RD_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_24 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RE1LD_1LE1LB_1RE0RF_---1RA_1LB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_25 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LF_0LB0RA_---1LC_1LD1LC_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_26 : ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_1RE0LC_1RF1RD_1LE0RG_0LG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_27 : ~halts (TM_from_str "1RB0LB_0LC1RC_1RA1LD_1LE0RG_1LF0LB_1LC---_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_28 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RG_0RE1LA_1RF1LG_---0RB_1RE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1138_29 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LC0LD_1LA1LE_1LD0RB_1RB1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
