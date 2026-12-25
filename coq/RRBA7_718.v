(* RRBA7_718.v — 30 machine-checked BB(7) RRBA proofs (shard 718) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_718_00 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LF0LD_1RE0RA_1RE1LC_0LC1RA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_01 : ~halts (TM_from_str "1RB1LG_1LC1RB_1LA1LD_1LE0LF_0LC0RF_1RG0RD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_02 : ~halts (TM_from_str "1RB1RC_1LA0LD_1LD0RD_0LE0RF_1RF1LG_0RC---_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_03 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RA0LD_0RC1LD_1LG1LF_1RD1LB_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_04 : ~halts (TM_from_str "1RB1RF_1LC0RC_1LD1LB_0LE---_0RF0LB_0RG1RA_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_05 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LG1LA_1RC1LE_1RA---_1LG0RF_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_0RA0RD_0LD0LE_1LF---_1RA0RG_1RC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_07 : ~halts (TM_from_str "1RB1RG_0LC1LF_0LE1LD_0LB---_1RE1LF_0RG0RA_1LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_08 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RB1RA_0LG0RE_0LA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_09 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RE_0LC1LE_1LA1LF_0RF0RB_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_10 : ~halts (TM_from_str "1RB0LB_0LC1RE_---1LD_1RA1LG_1RF0RE_1RD0LE_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_11 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LD_0RE1LF_1RA0LC_0RC0LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_12 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LC_0RE1LA_1LC0RF_1RB1RG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RF_0LA0RB_0RC1LA_1LG---_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_14 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_1LE0LG_1LC1LA_1LG0LE_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_15 : ~halts (TM_from_str "1RB0LG_0LC0RD_---1LA_1RE1LD_1RF0RA_1LC0LE_0LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_16 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD0LB_1RA---_1RF0LE_1LA0RA_1LF1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_17 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RD0RD_1RE1RC_0LF0LB_1LA0LB_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_18 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD1LG_---1LE_0RA0LF_1LA1LC_0LE0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_19 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LB_1LE0LC_1LA1LG_1LD1LG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_20 : ~halts (TM_from_str "1RB0RB_0LC0RC_1LG1LD_0RE0LE_1LF1RE_---1LG_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_21 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LD1RC_1LB1LE_0LA0LF_0LG1LB_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_22 : ~halts (TM_from_str "1RB0RC_0LB1RC_1LD0RA_1LE0LD_1LA1LF_---0LG_1LD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_23 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LE0RD_0RB1LB_1RA0LF_1LG---_1RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_24 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RE_0RG1LE_1RA1LB_0RG0LC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_25 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LC_0RB0LG_1RB1RA_1LB---_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_26 : ~halts (TM_from_str "1RB0RF_1LC0LE_0LD0LC_0RE0LA_0RA1LE_1RA0LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_27 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1LB---_1LG0RA_1RE0RE_1LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_28 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1LB1RF_1LG0RA_1RC---_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_718_29 : ~halts (TM_from_str "1RB0RF_1RC0LA_1RD0LB_1LE0LD_0LF1LC_1RG0RA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
