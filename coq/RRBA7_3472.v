(* RRBA7_3472.v — 30 machine-checked BB(7) RRBA proofs (shard 3472) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3472_00 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB0RG_0LF1LE_---0LF_1LC1LA_1RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_01 : ~halts (TM_from_str "1RB1LB_0RC1LE_1RD0RA_0LB0RF_0LF0LG_0LA0RA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_02 : ~halts (TM_from_str "1RB1LF_0LC0RD_1LD1LB_0LE0RG_1RD1RF_1LA1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_03 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LD1LB_1RE0RA_0LA0LD_0LG0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_04 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RA_1RG0LE_1LB1LF_1LE---_1LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_05 : ~halts (TM_from_str "1RB1RA_0LC0RD_1LA1LC_0LB1RE_0RF0RG_1RB---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_06 : ~halts (TM_from_str "1RB1RA_1RC1RC_1LD1LF_1LB0LE_---0LC_0LG0RA_0RC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_07 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA0LG_1RA1RE_0LB0RA_---1LC_1LE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_08 : ~halts (TM_from_str "1RB1RE_1LC1LE_0RA1LD_1RA---_1LB0RF_0LG1LC_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_09 : ~halts (TM_from_str "1RB---_0LC0RC_1RE1RD_1RC0LF_1LF1RG_0RA1LD_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_10 : ~halts (TM_from_str "1RB---_0LC1RE_1LG1LD_0RD1LA_1LF0RB_1LC1LE_0RE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_11 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_0RD1LA_1LB1RF_1RA0RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD0LF_1LE1RG_1LA1RA_0RB0RD_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_13 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RE_1LC1LB_1RA1RG_0RA1RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_14 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RE_0RE1LA_1LF1RG_0RE1LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_15 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD---_1RA1LE_0RG1LA_1LA1RA_0RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_16 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD0LB_0LG0RE_1LF1RG_1LB1RB_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_17 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RG0RE_0LB0LF_1RA---_0LE1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_18 : ~halts (TM_from_str "1RB1RA_0LC0RC_1LB1LD_1LA1RE_1RG0RF_0RE0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_19 : ~halts (TM_from_str "1RB1RD_1RC0RF_0LD0RA_1RA0LE_0RB1LD_1LG---_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_20 : ~halts (TM_from_str "1RB---_1LB1LC_1RD0LC_0RE1RC_1RF1RG_0RG0LG_1LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_21 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LB_1RC0LG_0LF1RB_1LA---_1RG1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_22 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RE1LA_1RF1RF_1LD0RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_23 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_0RC1LF_0LG0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_24 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_0LE---_1LF1LF_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_25 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RG_1LE1RC_1LA1RA_---1LC_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_26 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0LB_0LG0LE_1LC0RF_1LG1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_27 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0LE_1RA0LE_0RA1LF_1LG0LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_28 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1RF_1LE0RD_1RA0LF_0RB1LE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3472_29 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1LB_0LE0RB_1LF1LA_1RG0LD_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
