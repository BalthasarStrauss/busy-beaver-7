(* RRBA7_794.v — 30 machine-checked BB(7) RRBA proofs (shard 794) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_794_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_0LD1RF_1LE0LF_1RC0LA_1RG0RA_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_01 : ~halts (TM_from_str "1RB0RF_1LC0LB_0RD1LA_1LF0RE_1RA0LG_1RD0LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_02 : ~halts (TM_from_str "1RB0LC_0RC0LD_1LD0RD_0RE---_1LF1RE_0LA1LG_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_03 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LF1LD_1LE1LF_0LC---_1RA0LG_0RF1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_04 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD1LD_1RE1LE_1LC0RA_0LE0LG_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_05 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LD0LB_0LE---_1RA1LB_1LG0RE_0LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0RD1RE_0LF1RG_1LF1LB_0RE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_07 : ~halts (TM_from_str "1RB1LC_0LC0LB_1RD1LD_1LA0RE_0RD1RF_0RG1RD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1RD0LE_1LE0LF_---0LA_0LG0RA_1RG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LB1LD_0LE---_0RA1LB_1LE1RG_0LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_10 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LA_0RF0LE_---1LA_1RB0RF_1RD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1RB0LE_0LF1LG_1LB0LC_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_12 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LD0LE_1RF1RE_0LG1LC_---1RA_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_13 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD0LE_1LB1RC_0LA1LF_1LG1LB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_14 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD0RB_0RA0RE_0LC1LF_0LE1LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_15 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1RD_1LA0RF_0LG1LF_0RC1LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_16 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0RD_0RC1RD_1LB0RC_1RD0LG_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_17 : ~halts (TM_from_str "1RB---_1RC0LG_1LD1RA_0RF0LE_0RD0LD_1RA1LB_1RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_18 : ~halts (TM_from_str "1RB0LB_0LC0LG_---1LD_0LE1LG_1LF0LB_1RG1RG_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_19 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LA1RD_0RC0RB_1LF1RA_---1LG_0LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_20 : ~halts (TM_from_str "1RB0LE_1LC1RB_---1LD_0RA0LG_0LF1LB_1RG0RD_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_21 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD1RG_1LA0LE_0RC1RE_1LC0LB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_22 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0LF_0LE0LD_0RF0LB_0RB1LF_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_23 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LE1LD_0RE---_1LG1LA_0RB1LF_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_24 : ~halts (TM_from_str "1RB0RB_0RC0LB_1RD---_1LE0RA_0LF0LD_0LG0RD_1RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_25 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_1RB1LB_0LG1LF_0LA1LD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_26 : ~halts (TM_from_str "1RB0RC_0LC0LE_1RD1LB_1RA0RD_1LF1RF_1LD0LG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_27 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LC1LG_1LF---_1LA0RF_1LF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_28 : ~halts (TM_from_str "1RB1LA_0LC0RC_1RE1LD_0LB1LF_1RA1RG_---0LC_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_794_29 : ~halts (TM_from_str "1RB1LC_0LC0LE_1RD1LD_1LA0RF_---1LB_1RC0RG_1RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
