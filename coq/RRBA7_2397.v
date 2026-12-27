(* RRBA7_2397.v — 30 machine-checked BB(7) RRBA proofs (shard 2397) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2397_00 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD1RA_1LE1RF_1RC0LA_0RD0RG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_01 : ~halts (TM_from_str "1RB1LG_0LC1RG_1LC0LD_1LE1LG_1LF1LA_1LA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_02 : ~halts (TM_from_str "1RB1RA_1LC1RC_0RD0LD_1LE0LF_0RA1LG_1LA0LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_03 : ~halts (TM_from_str "1RB1RC_1LA1RG_1RA0LD_0RE1LC_1RF---_0RA0LC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_04 : ~halts (TM_from_str "1RB1RD_1LC---_0RG0LD_1RE1LE_1RA0RF_0LE0LB_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_05 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RG0LD_1RE1LF_1RA1RA_---0RB_1RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_06 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LE1LD_1LB0RG_1LF0RA_1RD1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_07 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RE0LD_1LE---_0RF0LB_1RG1RE_0RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_08 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD1RF_1LB0RA_1LC1LF_1LE0LG_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_09 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD0RA_1LB1LE_0RC1RC_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RA_1RA0LE_0RB1LF_0LA0LE_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE1LD_1RB1LB_0LF1RB_1RA1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_12 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LF1LD_1RA0RA_1LB1RC_0RD1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_13 : ~halts (TM_from_str "1RB1RE_1LC1RA_---1LD_0RE0LB_0RA0LF_0LD1LG_0LF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_14 : ~halts (TM_from_str "1RB1RF_0RC0RD_0LD1RG_1LE0LE_1LF1LF_1RA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_15 : ~halts (TM_from_str "1RB1RF_0RC1RD_1LA---_1LE1RF_0RG1LF_1RA0LE_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_16 : ~halts (TM_from_str "1RB1RG_1LB0LC_1LD0LF_1LE0RA_1LF1LC_1RD---_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_17 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RE1RD_---0RC_1LF0RA_1LC1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_18 : ~halts (TM_from_str "1RB---_1LC1LE_0LF0RD_1RG1RE_1RF0LF_1RD0LB_0RB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_19 : ~halts (TM_from_str "1RB---_1LC1RF_0RB1LD_1RE0LC_1RG1RD_0LE0RE_1RA1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_20 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RG0LD_1LA0LF_1RA1LB_0LC---_0RA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_21 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB0RA_1LF1LD_1RB1LG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_22 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LD_0LB1LA_1RF---_1LG1RG_1RC1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_23 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA---_1LF1LE_1RF0LD_1RG0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_24 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RE_1RB1LE_0RC0RG_1RD1LE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_25 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RD1LB_1RE1RG_1LA0RD_1RC0LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_26 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LC1RD_1LE1RF_0RD1LA_1RG0RB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_27 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RB1LA_1LE0RB_1LC1LD_1LG---_0RB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_28 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE1RD_1RF1RA_0LG1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2397_29 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RE_1LE1RC_1LA1RA_---0LG_0RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
