(* RRBA7_819.v — 30 machine-checked BB(7) RRBA proofs (shard 819) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_819_00 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LD_1LB0RE_0RA0RF_1LC0LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_01 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LD1LD_1RA1LE_1RB0LB_0RG1LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_02 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD1RF_0LE0LB_1LA0LC_1LG0RC_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_03 : ~halts (TM_from_str "1RB---_0RC0RG_0RD0RG_1LE1LG_0LF0RF_0RB0LD_1RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LD0LB_1LE1RA_1LA0RA_1RE1RG_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_05 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD0RG_0LE0RB_1LA0LF_0RC1LA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_06 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD0RA_1LE1LA_1RG0LF_1LC---_1RA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_07 : ~halts (TM_from_str "1RB0RB_0RC1LE_1LB1RD_0LB1RC_1LB0LF_0LA1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_08 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LB1RD_1LE1RC_0LC0LF_0LA0RE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_09 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LC_0LE0LE_1LF1LC_1LG1LB_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_10 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD---_0RB1LE_0LD0LF_0RG1LA_1RB1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_11 : ~halts (TM_from_str "1RB1LF_1LC1RE_1RE0LD_0RE0LA_1RA0RG_0RB0LC_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_12 : ~halts (TM_from_str "1RB1LG_1LC1RA_---0LD_1LE1LF_1RD1LA_1LD0RG_0LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_13 : ~halts (TM_from_str "1RB1RA_1LC0RC_1LG1RD_0RE0LE_0RA1LF_0LB0RD_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD1LC_1LA0LF_1LD1RB_0LG0RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_15 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LE0LD_1RD1RB_1LD0LF_1LG0RC_---0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_16 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_1RE1LF_1LG1RD_0LE1RB_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_17 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LB_0RA0LF_0LC1RB_1RA1LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_18 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_0LF1LC_0RA---_1RF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_19 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RC_1LG1LE_0LF1LA_0RG0RB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_20 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_0RF1RE_0LF0RC_0LF0RG_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_21 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LF1LA_0LB1RE_0RB1RB_1RA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_22 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_0RB0LE_1LF1LA_0LG---_1RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_23 : ~halts (TM_from_str "1RB1RG_1LC---_1RA0LD_1RE1LF_0RC0RA_1LE0LD_1RC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_24 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD---_0LB0RA_1LF1RD_0RC1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_25 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_0LF1RF_1RG0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_26 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LD1LB_1LA0LB_0RG1RF_0RD---_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_27 : ~halts (TM_from_str "1RB1LE_0RC1RD_0LD1RG_1LA0LA_1RF1LB_1RB1RE_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_28 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LB0LA_1LG1RF_1RG0RE_0LB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_819_29 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RA1LD_1RE0LC_1RF0LF_1RA1RD_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
