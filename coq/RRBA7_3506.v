(* RRBA7_3506.v — 30 machine-checked BB(7) RRBA proofs (shard 3506) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3506_00 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LC1LB_1RA0RF_1LG---_1RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_01 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD---_1LA0RG_1LF0LF_1RD0LD_1RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_02 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LG_0RE---_1LA1RA_0LG1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RC_0LD1LE_0LA1LA_0RB1RD_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_04 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0LC_0LE1LB_1RF0RG_0RG---_1RA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_05 : ~halts (TM_from_str "1RB0LG_1RC1RA_0RD1RC_1RE1LF_0RF0RB_1LG---_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_06 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RD1LB_---1RE_0LF0RC_0LB0RG_0RE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_07 : ~halts (TM_from_str "1RB0RB_1RC0LE_1LD0RA_1RA1LA_0LC0LF_0LG1RD_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_08 : ~halts (TM_from_str "1RB0RB_1RC0RG_1LD1RG_1RA0LE_1LA0RF_0LC---_0LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_09 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1LB_0LE0LG_0RF1LD_1RF0RA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_10 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LD_0RE1LG_1LF1RA_1LC0RD_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_11 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_1RA0RE_0LF0LD_1LG---_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_12 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0RD_0LF1LE_1LA---_1RA0RG_0LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_13 : ~halts (TM_from_str "1RB1LD_1LC1LF_---1LD_1RE1RG_0RA0LB_1RA0LB_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_14 : ~halts (TM_from_str "1RB1LE_0LC0RF_0LA1RD_1LA---_1RF0LG_1RC1RE_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_15 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RE_1LE1LB_0LA0RF_0LD0LA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_16 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RE1LD_1RA0LC_1RF1LG_---0RA_1RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_17 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LB_1RA0LD_---0RC_0LG1RB_1LG0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_18 : ~halts (TM_from_str "1RB1RE_1RC0RC_0LD---_1RG1LA_1RA0LF_0RD1LE_1LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_19 : ~halts (TM_from_str "1RB1RF_0RC1RD_0LD---_1LE0RC_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_20 : ~halts (TM_from_str "1RB1RF_1LC---_1RE1RD_1RC0RC_0RB1RF_1LF0LG_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_21 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RE_1RC1RG_1LE1RF_0RA1LG_1RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_22 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RE_1LC1RG_0RA1LF_0LG1LB_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_23 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1LA_0RF0LE_1LC1LF_1LE0RG_0LC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_24 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LA_---0LE_1LG1LF_1LE0RB_0LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_25 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB0RF_1RG0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_26 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_0RC1LF_0LG0LA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_27 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_1RE0RD_1LA1RA_1RA1LG_1RG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_28 : ~halts (TM_from_str "1RB0RG_0LC---_1RA1RD_1LE1RD_0RC1LF_1RG0LE_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3506_29 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LF0RD_1LE1LA_1LA1RC_0LE1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
