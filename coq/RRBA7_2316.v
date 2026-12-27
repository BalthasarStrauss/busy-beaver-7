(* RRBA7_2316.v — 30 machine-checked BB(7) RRBA proofs (shard 2316) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2316_00 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD0LD_0LE1RC_---1LF_1LA0RB_0LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_01 : ~halts (TM_from_str "1RB1RC_0LC0RE_---1LD_0LE1LE_1LF0RG_1LA0LA_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_02 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD1LA_1LC---_1LG1LF_1RC0LE_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_03 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RG_1LE1RF_1RG0LF_1RC0LG_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_04 : ~halts (TM_from_str "1RB---_0RC0RA_1RD0LD_0LE0RG_0LF1LF_1LC0RG_0RG1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_05 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0RE_1LC1RG_0RA1LF_0LG0LG_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_06 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1LF_0LB---_1LA1RA_0RG1LA_0RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_07 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LD1RG_0RE1LA_1RF---_0RB0LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_08 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RF_0LA0RB_0RC1LA_1LF1RG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1LA_1LE1RF_1LA1LC_0RG---_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_10 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_0LE---_1LF0LF_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_11 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD---_0RG1LE_1RF0LD_1RG1RE_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_12 : ~halts (TM_from_str "1RB0RF_1LC---_0RE1LD_1RE0LG_1RA1RF_1LD1RD_0RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_13 : ~halts (TM_from_str "1RB1LA_1LC1RF_1LE0RD_0LF1RC_0LA1LC_1LG---_0LE0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_14 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LF1LA_0LC1RE_1RC0RB_0LA1LB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_15 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0LD_1RE0LF_1RA0LC_0LG1LC_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_16 : ~halts (TM_from_str "1RB1RG_1LC0RC_0RE0LD_0LB0LF_0LA1RA_1RF1LD_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_17 : ~halts (TM_from_str "1RB0RC_0LC---_1RE1RD_1RC0LF_1LF1RG_0RG1LD_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_18 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1LA_0LC1RE_1RF0RB_0RD---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_19 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_---1RE_0LF0LG_1RF1LG_0LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_20 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LE_0RE---_1LG1LF_1LE0RB_0RG1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_21 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RA0LD_1RE0LF_0LF1RA_---1LG_0RB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_22 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RE1LD_1RA0LC_1RF---_1RA0RA_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_23 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA1LD_1RE0LC_1RF1RD_0RA1RB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_24 : ~halts (TM_from_str "1RB0RD_1LC1LD_1LG0RA_0LE1RC_1LF---_0LB0RD_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_25 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD---_0RA1LE_1RF0LD_1RG1RE_0RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_26 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RD_0LA1RF_1LB0LA_0RG---_1RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_27 : ~halts (TM_from_str "1RB1RD_0RC0RD_0LD---_1LE1RG_0RA1LF_1RG0LE_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_28 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD1RE_---1LE_1LG1RF_1RD0RB_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2316_29 : ~halts (TM_from_str "1RB0RB_1RC1RD_1LB0LE_1RA0RC_1RD1LF_---0LG_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
