(* RRBA7_1505.v — 30 machine-checked BB(7) RRBA proofs (shard 1505) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1505_00 : ~halts (TM_from_str "1RB1LA_0LA1LC_0LF1RD_0RF0RE_1LF0RD_1LC1LG_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_01 : ~halts (TM_from_str "1RB0RB_0RC0RE_1RD1RA_1LE1LG_1LF1LA_1LG---_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_02 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LA_1LE0RF_0RB1RA_0RC0RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_03 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0LA_1LE---_1LG1RF_0RA1LC_1LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RG1LD_1LE0LF_1LA1LG_0LB0RF_0RD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_05 : ~halts (TM_from_str "1RB---_1RC1LF_0RD0RG_1LE0RE_0LB1RA_0LG0LD_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_06 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0LF_1LA1LE_1LA0LD_0RF1RG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_0RD0RB_1LG1RB_0RB1LE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_08 : ~halts (TM_from_str "1RB0RE_0LC1RA_---1LD_1LE1LB_0LF1LF_0RA0LG_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_09 : ~halts (TM_from_str "1RB1LE_0RC---_0LD1RF_1LE0LA_0LA1LC_0RD0RG_0LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_10 : ~halts (TM_from_str "1RB---_0RC0RB_1LC0LD_1RB1LE_1LG0LF_1LA1LD_0RB0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_11 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LE0LA_0LC1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_12 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RA0LD_1LA0LC_1RF1RG_0RG---_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_13 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RA0LD_1RC0LG_1RF---_1RA1RA_0RF0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LF1LA_0RB0RE_1RC0LA_0LG0LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_15 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RF0RD_1LA1LE_1LC0LD_---0RB_1LD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_16 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LE1LD_1LA---_1RF1RB_0LA0RB_0LC0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_17 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_1LE1LF_1RD---_0RB0LG_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_18 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LD0LB_1RE1RG_1LA0RA_1LE1RA_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_19 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LE1RD_1LA0RC_0LF1LD_0RF1RC_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_20 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LB_1LE0LG_1LF---_1LA1RG_0LC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_21 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LE0RG_---0RF_0LG1LB_0LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_22 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_1LF1LG_---1LB_0LA1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_23 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_1LD0LB_0LG0RD_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_24 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_0LF0LC_0RF0RB_0LG1RE_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_25 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RD1LB_---0RA_0LB1LG_1LA1RF_0LC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_26 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD1LG_1RE0LC_0RF0RD_1LC1RB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_27 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD1LC_1LE0RA_0LD---_1LB0LF_1RB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_28 : ~halts (TM_from_str "1RB---_0RC0LG_1RD1RF_0LE1LE_0RB1LF_1RG0LD_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1505_29 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_0LC1LE_0LF0RF_0RG1RB_1RG0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
