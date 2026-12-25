(* RRBA7_489.v — 25 machine-checked BB(7) RRBA proofs (shard 489) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_489_00 : ~halts (TM_from_str "1RB1RG_0LC0RF_1RF1LD_0LE0LF_1LA0LB_0RG---_1LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_01 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RD0RD_0RE1LA_1LD1RE_0LG1LD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_02 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RF0LD_1LA0LE_0LC1LG_0LG1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1LA_1RE1RF_1LA1LC_0RG---_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_04 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1RA_---0LE_0LG1LA_0RB0LE_1LF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_05 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RB_1LA1RD_0RF1LB_1RG---_0RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_06 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0LC_1LE0LD_0RF1LC_1RG0RE_0RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RD_1LA0LB_0LD1RA_0RA1RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_08 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LC_0RE---_1LA1RA_0RB1LG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_09 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RC_0LE0RB_---1LF_0LA0LC_0LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_10 : ~halts (TM_from_str "1RB1LB_0RC1LD_0LD1RE_0RE1LF_1LD1RC_1LG0LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_11 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RF_0RB1LE_1RF0LD_1RA1RE_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_12 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1LA_1RE0RE_1RF1RD_1RA0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_13 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1RD_1RE1RA_1LF0LD_0RB0LA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_14 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1RF0LF_1RG0RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_15 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RF0LD_1RE1LF_1RA1RA_---0RG_1LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_16 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LD0LE_1RA1RE_0RF1LA_1RG---_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_17 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LF_1LA---_1LF0RB_0LG1LE_0RC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_18 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LC1LD_0LE1LE_1RA0LG_---1RE_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_19 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LC_1LA1LE_1LF0RG_1LD0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_20 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD0RG_0LE0RA_0LC1RF_1RE---_0RB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_21 : ~halts (TM_from_str "1RB1LA_0LC1RG_1LC0LD_1LE1LG_0LF1RA_1RA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_22 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LD_1LE1RA_1RG0LF_0LG1LE_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_23 : ~halts (TM_from_str "1RB1LC_0LC1RE_1LG0LD_1RA1LA_1LF0RB_1LD1LE_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_489_24 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD---_0RA1LE_1RF0LD_1RA1RE_1LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
