(* RRBA7_2327.v — 30 machine-checked BB(7) RRBA proofs (shard 2327) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2327_00 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1LC_---0RA_1LB1RA_1LG0LA_1RE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_01 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1LA_---0LC_1LG1RA_1RG0RF_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_02 : ~halts (TM_from_str "1RB1RG_0LC1LG_0LA0LD_1LE---_1LF1LB_0RG1LC_1RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_03 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RE0LD_1LB0RF_1LB1RF_0RA0RB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_04 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LA_1RE0RF_1LB0RG_1LE0LE_0LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_05 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LG_0LE0RF_0LF1LF_1LC1RB_0LE0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_06 : ~halts (TM_from_str "1RB---_1LC1LG_1LE0RD_1RB1RE_1LF0RD_0LA0LB_1LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_07 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LF_0LE1RA_0LA1LC_0RG0LG_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_08 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0RD_0RG0LE_0LF1LF_0LC0RF_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_09 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LF_1RE0LF_1LC0RB_1LG1LD_1RD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_10 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LD_0RE1LA_1RF0LB_0RG---_1RC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_11 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF0LE_0RA0RF_1LC0LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_12 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_1LA0RG_0LD---_0RG1LC_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_13 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RE_1LB0RA_1RF1RD_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_14 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RA_1RB1LE_0LF0LB_1LB1LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_15 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RC_1LG1RA_0RF1LA_1RF0RB_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_16 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1LA_1RE1RG_0LB1LC_1LA1RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_17 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RD0LB_1RE1RA_1LA0RA_0LG0RB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RD0LB_1LA0RA_1RD1RG_1LD1RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_19 : ~halts (TM_from_str "1RB0RE_0LC0RD_1LF1LD_1RA1RF_1LC---_1RD0LG_0RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_20 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_0RE1LC_1RA0LF_1LB1RG_1RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_21 : ~halts (TM_from_str "1RB1LB_1LC1LA_1LE0RD_---1RE_1LF0RG_0RC0LB_1RF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_22 : ~halts (TM_from_str "1RB1LE_0LC0RE_0RA1LD_0LE---_1LF0RG_1LA0LA_1LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_23 : ~halts (TM_from_str "1RB1LF_0RC---_1LD1RD_1RE0LA_1RF1RC_0RG1LD_1LC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_24 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA1RF_1RG1RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_25 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LA0LD_1LE0RA_1LF1LD_1LA---_0LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_26 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD1RF_1RA1LE_0RC0RB_0RG0RA_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_27 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LF0LD_1LE1LC_1RA0RA_1RD0LG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_28 : ~halts (TM_from_str "1RB1RE_0LC1RD_0RA1LA_0RE1RA_1LC1LF_---0LG_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2327_29 : ~halts (TM_from_str "1RB1RE_0RC0LD_0LD0RA_1LA0LF_1RG1LB_1RE1LB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
