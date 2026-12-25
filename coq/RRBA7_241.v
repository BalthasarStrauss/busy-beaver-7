(* RRBA7_241.v — 23 machine-checked BB(7) RRBA proofs (shard 241) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_241_00 : ~halts (TM_from_str "1RB1RG_0LC0RA_1LE1LD_1LB0LB_0RF1LA_---0RE_1LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD0LC_0RE1LF_0RB1RE_1LG0LA_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_02 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RA1LA_0RD1LE_0LF1LC_0LG---_1RC0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_03 : ~halts (TM_from_str "1RB0RG_1LC0RG_1LF0LD_1LE---_1LB1LG_1RG0RF_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_04 : ~halts (TM_from_str "1RB1LE_0RC1LC_0LD0RD_1LA1RD_1LF1LG_0RD---_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_05 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD1LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_06 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RF_1RG1LE_0RC0LA_1RB1RA_0RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_07 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LE0LG_---0RF_0LG1LB_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_08 : ~halts (TM_from_str "1RB0RB_1LC1LE_1LF0LD_0LE0RG_1RF0LC_0RA0RD_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_09 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RG0RE_0LB0LF_1RA---_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_10 : ~halts (TM_from_str "1RB1RA_1LC1LA_---0LD_1LE1LF_1RE0RA_0RE0LG_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_11 : ~halts (TM_from_str "1RB0LB_0LC0RD_0RC1RD_1LE1RF_0LG1LF_1LA0RD_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RC0RD_1RF1LE_0LF1RG_0LB0LA_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_13 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RC_0LA1LC_1LG1LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_14 : ~halts (TM_from_str "1RB1LB_0RC1LB_1LD1RC_0LE1LF_---0RA_1RE1LG_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_15 : ~halts (TM_from_str "1RB1RC_0LA1RA_1LD0RF_1LA1LE_1LC0LD_0RG1RD_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_16 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RE0LD_1LB1LF_1RA1RB_0RA0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_17 : ~halts (TM_from_str "1RB0RC_0RC---_1RD0RA_1RE0LC_1RF0LD_1LG0LF_0LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_18 : ~halts (TM_from_str "1RB1RC_0RC0RG_1RD0LD_1LE0LC_1RF1LF_0LD0RB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_19 : ~halts (TM_from_str "1RB---_0RC0RF_1RD1RG_1RE0LF_1RF1RC_1LC0LG_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_20 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RA1LD_1LE0LE_0LF1LG_1RF1RA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_21 : ~halts (TM_from_str "1RB---_0RC1RC_1RD0RG_1LE1RF_1RG0LF_1RC0LG_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_241_22 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LD1LB_1LE0RA_1LF0RA_1RE---_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
