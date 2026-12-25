(* RRBA7_566.v — 23 machine-checked BB(7) RRBA proofs (shard 566) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_566_00 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD1RE_1RC0LB_1RC0LF_0RG0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_01 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD0RC_1LF0RE_1LG1LB_0LD1LE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_02 : ~halts (TM_from_str "1RB0RF_1LC0RB_1LG0LD_1LE0RA_1RF0RG_---1RD_0LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_1LF1RG_1LF1LG_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_04 : ~halts (TM_from_str "1RB---_1LC1RB_0LG1LD_1LE0LC_0RE0LF_0RA0RB_1RE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_05 : ~halts (TM_from_str "1RB---_1LC1RB_1LE0LD_0RD0RB_1LF0LC_1LG1RE_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_06 : ~halts (TM_from_str "1RB0LB_1LC---_1LE1LD_0LC0RG_1RF0LA_1LA1RG_0RD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_07 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RA1LE_0LF1LC_1LC---_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_08 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1LE_1RE0RA_0RA1LG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_09 : ~halts (TM_from_str "1RB0RG_0LC0RA_---1RD_0LE1LB_1LF1LE_1RD0LG_1RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_10 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD1RA_0RB0LE_0LF1LB_1LD0LD_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_11 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LB0RD_1LA1RD_1LG1LF_1LC0LA_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_12 : ~halts (TM_from_str "1RB0RD_1LC1RG_---1LD_0LE1RE_1LF0LB_0RG0LD_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_13 : ~halts (TM_from_str "1RB1RA_0LC0LF_0RD1LC_1LE1RD_---1LF_1RG1LG_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_14 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE0RC_1LC1LA_0LG0LE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_15 : ~halts (TM_from_str "1RB---_1LC1RE_1RG1LD_0RB0LF_1RA1RF_1RA0LG_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_16 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LA1LA_1LB0RE_0RF0RG_1RA---_0LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_17 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RE_1LE0RC_0RA0LD_0LG1RA_1LB1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_18 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD1RD_1LG1RE_1RF0RB_0LA---_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_19 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LF1LD_1LE1LG_1RA---_0LC1RA_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_20 : ~halts (TM_from_str "1RB0LF_1RC0LG_1LD0RD_1RA1RE_1RD1LA_---1LB_1LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_21 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA1LD_1RE0LC_1RF1RE_1RA1RD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_566_22 : ~halts (TM_from_str "1RB1LG_1LB0RC_0RF0RD_1LE1LA_1LF1LD_0LA0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
