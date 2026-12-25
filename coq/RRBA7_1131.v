(* RRBA7_1131.v — 30 machine-checked BB(7) RRBA proofs (shard 1131) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1131_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RB_0RF0LE_0LD1LC_0RB1RG_0LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_01 : ~halts (TM_from_str "1RB0LG_0LC1RE_0RC1RD_1LE1RF_0LC1LF_1LA0RD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_02 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LD1RC_1LA1LE_0RB0LD_1RB0LG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_03 : ~halts (TM_from_str "1RB1RB_0RC0RA_1LD0RB_1LE0LF_1RC0LC_0LG---_0LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_04 : ~halts (TM_from_str "1RB1RC_0LA0RD_1LD1RF_0RE0LD_0LF0RA_1LG---_1RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_05 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RC_0LE0LG_0LA1LF_1LB0LD_1LF0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_06 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0RE_0LE1RG_1LB0LA_0LE1LG_1LF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_07 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_0RB1RE_1RG---_1RE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_08 : ~halts (TM_from_str "1RB0LG_0RC1RB_0RD1RB_0LE0LB_1LD1LF_0LA1LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LD0LB_0RE---_1LF0RG_0LG1RG_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RC1LA_1LB0LE_1RA0LC_---1LG_0RE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_11 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD0LE_0LC---_1LF1LE_0RB1LG_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_12 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LA1LD_1LE0LC_1LF---_1LC0RG_1LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_13 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RB_0LE0RE_0LG0LF_1LD0RC_0RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_14 : ~halts (TM_from_str "1RB---_1LC0LB_0RE0LD_0LB0RE_1RF1RA_0RG1RE_1LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_15 : ~halts (TM_from_str "1RB---_1LC0LE_1LG0RD_1LE1RD_1RG1LF_0LA1LB_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_16 : ~halts (TM_from_str "1RB---_1LC1LF_0LB0LD_1RE0RF_1RC0LA_1RG0LE_1LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_17 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB1LD_1RB0LE_0RF0LA_0RG---_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_18 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LC0LA_0RA1RE_1LF---_1RF0LG_0LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_19 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LC0LA_0RA1LE_0LF0LG_1LB---_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_20 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LG1LD_1LE1RF_1RD0LC_1LC0RD_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_21 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE1RE_0RA1LB_0LD1RF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_22 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LB1RD_0RE---_1LA1RA_1RF1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_23 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_1LA1RB_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_24 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LC_1LE1RA_0RB1LA_0RA1LF_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_25 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LA1LD_1LC0LG_1RB0RF_0LB0LC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_26 : ~halts (TM_from_str "1RB0RA_1RC1LB_0LD0RA_1RD1LE_0LF0LB_1LG0LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_27 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD1RB_0LB0LE_1LA0RF_1LC---_1RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_28 : ~halts (TM_from_str "1RB1LA_0LC1LE_0RC1RD_1LB1RE_1LF0RD_1RA0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1131_29 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD1RA_1LE1RC_---1LF_1LG1LD_1LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
