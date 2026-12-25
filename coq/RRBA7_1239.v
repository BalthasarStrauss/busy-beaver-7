(* RRBA7_1239.v — 30 machine-checked BB(7) RRBA proofs (shard 1239) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1239_00 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD0LE_1RE---_0LF1LC_0RF1RG_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_01 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0RE0LE_0RA0LD_0LC0LG_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_02 : ~halts (TM_from_str "1RB---_1RC1LG_0RD0RB_1LE1LA_1RF0LD_1RG0RE_1LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_03 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1LF_0LE0LD_0RF0LC_1LE0RG_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0RG_0RB1LD_1RF0LD_0RG1RB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_05 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LC0LA_1LE1RC_0RB1RE_1RG---_1LE0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_06 : ~halts (TM_from_str "1RB0LD_0RC1RA_1LD1RF_0LE1LD_0RB1LE_0RA0RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_07 : ~halts (TM_from_str "1RB0LD_1LC1RC_1LA0RC_1RB1LE_1LB0LF_---0LG_1LD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_08 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RD_1LE1RC_1LG0LF_0RA0RC_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_09 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RG1LA_0RF0LC_0LD0LB_0LC---_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_10 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RG1LA_0RF0LC_0LD1LD_1RA0LB_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1LA_1LE1RG_1LF1LC_1LA1RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_12 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD1RE_1LD1LE_1LA0RC_0LG---_0RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0RC_1LA---_0RB1LA_1LG0LE_0RE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_1LE0LF_1RB0RE_1LA---_1RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_15 : ~halts (TM_from_str "1RB0RA_0LB1RC_1LD1LA_1LA0LE_1LF0RD_1LG---_0LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_16 : ~halts (TM_from_str "1RB0RA_1LC1LG_1LF0RD_0RC1LE_1RC0LF_1LA0LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_17 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LA1LD_1LB---_0RF0LB_0LG0RE_1LG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_18 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RE0LD_1LE0LF_1RB1LF_0LC1RG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_19 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LB0LE_0RF0LC_1RG---_1RB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_20 : ~halts (TM_from_str "1RB0RG_0LC1LB_0LD1LB_0RE0RB_1RD1RF_0RA1RB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_0RB1LE_0RF0LF_1RA0LC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_22 : ~halts (TM_from_str "1RB1LC_1RC1LB_1LD0RF_1LE1LA_0LB---_0RD0RG_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_23 : ~halts (TM_from_str "1RB1LE_0LC0RD_0RC1LA_1RE0RE_1LF1LC_0LB0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_24 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA0LF_1RB0RA_0LC1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_25 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0RG_1LE0LD_1LF---_0RG0LG_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_26 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_---1RB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_27 : ~halts (TM_from_str "1RB1RF_0RC0RC_0RD0LA_1LD1RE_1RG1LC_0LF0LE_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_28 : ~halts (TM_from_str "1RB1RF_1LC0RG_1LB0LD_1LE---_0RA1LB_0RA1RB_1LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1239_29 : ~halts (TM_from_str "1RB---_1LC0RD_0LG1LA_1LE1RD_0RB1LF_1LB0LE_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
