(* RRBA7_2552.v — 30 machine-checked BB(7) RRBA proofs (shard 2552) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2552_00 : ~halts (TM_from_str "1RB---_1RC1RD_1LC0LD_1LE1RA_1RG0LF_0LG1LE_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_01 : ~halts (TM_from_str "1RB0LA_0RC1RA_1RD1RE_0RE0LE_1LF0RG_1RG---_1LG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_02 : ~halts (TM_from_str "1RB0LB_1LC0LG_---0LD_1RE1LB_1RF1RE_1RB1RD_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_03 : ~halts (TM_from_str "1RB0LC_0RC1RD_1RD1LE_1LA1RA_0RF0RG_---1RE_1LA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD1LG_1LE1RA_1LF0RF_0RD1LD_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_05 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LG0LE_0RA0RF_1LC---_0RF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_06 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LF1LB_1RA1RG_1RB0RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_07 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LB---_1LF1LE_1RF0LD_1RG0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_08 : ~halts (TM_from_str "1RB0LD_1RC1RA_0RD1RG_0RE1LA_1RF---_0LG0RB_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_09 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RE_1RE1LA_0LF---_1RG0RF_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_10 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF---_1LD0RB_0LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_11 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RG_0RE1LA_1RF1LF_1LA0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_12 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB0RF_0RG0LC_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_13 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB0RF_1RG0LF_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_14 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB1RF_0RG0LB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_15 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RE_0RB1LA_0LB1RF_0RG0LF_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_16 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LD---_0RG0LE_1RA0LF_0RG1LD_1RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_17 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD---_1LE1LE_0RF1LA_0RG1RF_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_18 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD---_1LA0RG_1LF0LF_1RD0LD_1RF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_19 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LA1RB_0RB1RA_1LG1LF_0RC0LA_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_20 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD1RD_1LB1RA_0LG0LF_0RA0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_21 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1LG_1LE1RC_1LA1LF_0LG---_1LD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_22 : ~halts (TM_from_str "1RB0LE_1RC0RE_1LD1RA_0LA0LA_0RF1LD_1RG---_0RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_23 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LD_0RD1RE_1RA1LF_0RC0LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_24 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RG_1RF1LA_0RD1LA_---0RB_1LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_25 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RG_1RF1RA_0RD1LA_---0RB_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_26 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RF_0LA0RB_0RC1LA_1LG---_1RG1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_27 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_0LA---_0LE1LF_0RC1LB_0RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_28 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_0LA---_0RF1LA_1RF0RB_1LC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2552_29 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_0LA---_0RF1LA_1RG1LA_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
