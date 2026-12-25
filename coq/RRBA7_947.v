(* RRBA7_947.v — 30 machine-checked BB(7) RRBA proofs (shard 947) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_947_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LB_1RE0LF_0RA1RD_0RE1LF_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_01 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RA_1LB1RB_0RB1LF_1LB0LG_0RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_02 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RD0LB_1LF0RE_0LD1RA_1LC1LG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_03 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LG_0LE0RE_0RF0LC_0RB---_1RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_04 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD1RC_1LB1RG_0RF1LF_1RC0LA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_05 : ~halts (TM_from_str "1RB---_1LC1RB_0LE1RD_0LF0RB_1RA1LD_0LG0LC_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_06 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_1LB1LE_1LA1LG_0LA0RB_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_07 : ~halts (TM_from_str "1RB0LE_0LC0RD_0RA0RD_1LE1RD_0LC1LF_1LG1LA_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_08 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LA_1LD1RE_1RF1LC_1RG1LC_0RB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_09 : ~halts (TM_from_str "1RB0RA_1LC0LF_1LD0LD_1LE1LA_1RA0LG_---0RD_0LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_10 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LG0LD_1LE0RD_1RF0LF_0LB0RA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG0LD_1LE0LF_1RC0LF_0LC0RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_12 : ~halts (TM_from_str "1RB---_1LC1LE_---1LD_0RE0RG_1RD0LF_0LD1LB_1LF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_13 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RB1RA_0LG0RE_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_14 : ~halts (TM_from_str "1RB0RG_1LC1RB_1RF1LD_1LA1LE_0LG0LC_0RB0RB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_15 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_---0RE_1LF1RE_0RF1LG_0LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_16 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LB_0LE0RB_1RD1RE_1RG0RG_0RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_17 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LF1RC_1RF0RG_1LA0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_18 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0LE_0LA0RB_1LA0LF_0LG0RE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_19 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD0RF_1LE1RB_1RA---_0LE1LA_0RD1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_20 : ~halts (TM_from_str "1RB---_0LC1RE_1LD0RD_1LA0LF_1LF0RB_1LG1LE_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_21 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RA_1LE1RD_0LB1LG_1RA0RC_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_22 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_0LE0RD_0LF1LF_0RA0RG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_23 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RD_1RF1RC_1LB1LG_1LB0LE_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_24 : ~halts (TM_from_str "1RB0RF_0LC1LD_1RE0LD_0RE1LC_1RA1RC_1LA1RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_25 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RD1LD_1LB0RE_1RG0RA_---1RE_1LB0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_26 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LE1LD_0LC1LG_0RF1LE_1RA0LE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_27 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1RA_1RG1LE_0RA0LF_1RB0LG_0RA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_28 : ~halts (TM_from_str "1RB1RG_0RC1LE_1LD0RA_1LB1LF_0LF---_1RC1LC_0LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_947_29 : ~halts (TM_from_str "1RB1LF_0RC1RA_1LD1RF_0LE0LB_1LA0LC_1LG0RC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
