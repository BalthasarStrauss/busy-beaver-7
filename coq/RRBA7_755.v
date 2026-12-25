(* RRBA7_755.v — 30 machine-checked BB(7) RRBA proofs (shard 755) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_755_00 : ~halts (TM_from_str "1RB0RC_1LA0RF_0LD1LC_0LE---_0RE1RF_1LG1RB_1LG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_01 : ~halts (TM_from_str "1RB1RA_1RC0RB_0LC0LD_1LA1LE_0RF0LG_0RA1LD_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_02 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LD1LA_1LE---_1LF1LE_0RG0RF_0RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_03 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RE0LE_0RA1LF_0LB0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_04 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1LF---_1LG1LA_1LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_05 : ~halts (TM_from_str "1RB---_1LC0RB_1RF0LD_1RE1LE_1LB0LG_1LC1RB_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_06 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RA1LE_0LF1LC_0RB---_1RF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_07 : ~halts (TM_from_str "1RB0RA_0RC1LE_0RD1RD_1LB1RD_1LF0LB_0LG---_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_08 : ~halts (TM_from_str "1RB0RB_1LB0RC_1LG1LD_0RE0LE_1LF1RE_---1LG_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_09 : ~halts (TM_from_str "1RB0RC_1LC1RF_1LE1LD_0RA1LG_0LF---_1RA0LD_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_10 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LD0RG_0LE0LA_1RG1LF_0LG---_1LA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_11 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LG_1RF0LE_0RD0LE_0RC0RG_1RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_12 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RB_1RF1LE_0RF0LA_0RA0RB_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_13 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD1LB_1LA0LF_---0RF_0RG0LC_1LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_14 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LG0LD_1LE0RD_1RA0LF_0LB0RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_15 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD---_1RA1RE_1RD0LF_1LA1LE_1LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_16 : ~halts (TM_from_str "1RB---_1LC0RA_1RD1RC_0LE0LB_0LG1LF_0LD0LF_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_17 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LE1LF_1RB1RE_0LB0LG_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_18 : ~halts (TM_from_str "1RB0LB_1RC0RF_1RD0RC_1RE1LE_0LA0RA_0LG---_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_19 : ~halts (TM_from_str "1RB0LC_0RC1RE_0RD0LF_0RE---_1LF1RA_0RG1LA_1RE1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_20 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD0LA_1LE---_0LF1LC_1LA0RE_0RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_21 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LE0LD_1LA1LF_0RF0RC_0LA1RE_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_22 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RC_0LE1LF_---1LF_0LA0LG_1LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_23 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_1LA1LF_0LA1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_24 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RC0RA_1LE1RD_1LF1LB_0RG1LG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_25 : ~halts (TM_from_str "1RB0RG_1LC---_1RD1RC_0LE0RF_1LC1LE_0LD1RA_1LF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_26 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD1RC_0LF1LE_1LA0LD_0RB1LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_27 : ~halts (TM_from_str "1RB1LE_0RC1LE_1LB0RD_1LA1RD_0LG1LF_1LC0LA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_28 : ~halts (TM_from_str "1RB1RA_1LC1LA_---1LD_1LE1LF_1RE0RA_0RE0LG_1LC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_755_29 : ~halts (TM_from_str "1RB1RG_1LC1RA_0RA0LD_1RE1LE_0LB0LF_0RC0LC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
