(* RRBA7_662.v — 30 machine-checked BB(7) RRBA proofs (shard 662) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_662_00 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0RB_1RE1RD_1LF1RC_0RB0LG_1LF0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RC_0LA1LF_0RB1LB_0RA1LG_1RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_02 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RF0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_03 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LC0LD_1RA1LD_0RB1LE_0LA0RG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_04 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RD_0LA0LG_1LF0RE_0RB1LD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_05 : ~halts (TM_from_str "1RB1LE_1RC0LD_0RD---_1LE0RF_1LA1LF_1RG0LB_0LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_06 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RA_0LF0LE_0RB1LB_1LB0LD_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_07 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RF1LD_1LE1LA_0LF0LB_0LG0RB_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LA0LE_1LF---_1RA0LG_1RG1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_09 : ~halts (TM_from_str "1RB0RE_1RC1LG_0LD0LA_1LC1LE_1RF0LB_1LD0RF_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_1LE1LE_1LB0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_11 : ~halts (TM_from_str "1RB---_0RC0LA_0RD0LB_1LE1RD_1LC1LF_1LG0LE_0RB0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_12 : ~halts (TM_from_str "1RB---_1LC0LE_0RG0RD_1LE1RD_1RG1LF_0LA1LB_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_13 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LB1RD_1LA0RE_1RC0LD_1LG0RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RB_1LG1LE_1LF0LA_1LB0RF_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_15 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1RD_1LF0RE_1RG1LF_0LA0LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_16 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RC_1RE1RA_1LF0LG_1LC1LA_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_17 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LB0LE_0LA1LF_0LG1LB_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_18 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1RC0LE_0LA1LF_0LG1LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_19 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LG_1LE1RB_0RG0LF_0RE0LE_1RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_20 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LD0RA_1RG0LE_1LB0LF_1LD---_0RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_21 : ~halts (TM_from_str "1RB1LE_1LC0RC_1LD1RC_0LG1LA_1LF0LD_1LA0RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_22 : ~halts (TM_from_str "1RB1RA_1LC0LA_---1LD_1LE1LF_1RE0RA_0RE0LG_1LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_23 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RA0LD_0RD1LE_1LB0LC_0LG0RF_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_24 : ~halts (TM_from_str "1RB1RA_1LC1LA_0LG0LD_1LE1LF_1RE0RA_0RE0LC_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_25 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1RF---_1LG0RA_1LF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_26 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RF0LD_0LE0LF_1LC0LE_1RE0RG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_27 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_---1LE_1RE0LF_1LB1LD_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_28 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD1RE_0LA1RG_1RC0LF_0RA1RD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_662_29 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RF1RE_1LF1RB_---0RG_1LB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
