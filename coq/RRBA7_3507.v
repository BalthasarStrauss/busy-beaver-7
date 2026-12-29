(* RRBA7_3507.v — 30 machine-checked BB(7) RRBA proofs (shard 3507) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3507_00 : ~halts (TM_from_str "1RB1LB_1LC0RE_1LD1LB_1RA0LG_0LF1RB_1LF0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_01 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1RA_1LG0RE_1LA1RF_0RB---_1LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_02 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RA_1RE1RG_1LA1RD_1LE0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LG1LA_0LC1RE_1RB0RB_0RB---_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_04 : ~halts (TM_from_str "1RB1RB_0RC---_1RD0LG_1RE0RE_1LF1RC_0RA0LC_1RC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_05 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_1RE1LC_0LF0RA_1LC0RD_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_06 : ~halts (TM_from_str "1RB1RD_0RC1LE_1RD1RG_1LE1RE_1RA0LF_1LE1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_07 : ~halts (TM_from_str "1RB1RD_0RC1RG_1LD1LF_1LE1RE_1RA0LC_0RB1LE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_0RG0LD_1RE0LF_1RA1LA_---1LC_0RE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_09 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LB_1RA0LD_---0LF_1LG1RB_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_10 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LB_1RA0LG_---0RC_0LC1RB_1RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_11 : ~halts (TM_from_str "1RB1RF_1LC---_0RA1RD_0RB1LE_0RC0LF_1RG0LD_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_12 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0RB_1LE0RE_0LF1RA_0RG0LG_1LB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD1LF_1LE---_1LA1RA_0RG0RA_0RE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_14 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD---_1LA1RA_1RD1LF_0RG1LA_0RD1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_15 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LA_1RF0LE_1LC1LF_1LE0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_16 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LE1LA_0LA1RE_0LF0LG_1RA1LD_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_17 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0LA_1LF1LE_1LC0RF_1RG0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_18 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1LD_1LE1RG_0LF0LE_1RF0RD_0LE0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_19 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_1RA0LC_0LA1RF_1RG0LA_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_20 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD0RA_1RA0LE_0RF1LD_1RC---_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_21 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD---_0LB0RA_1LF1RD_0RE1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_22 : ~halts (TM_from_str "1RB---_1LC1RA_0LG0RD_0RE1LD_0RB0RF_1RD0LB_1LE1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_23 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LA0RD_1RE1RG_1LB0RB_1LE1RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_24 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA1RG_0RB1LF_1RF0LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_25 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD1RE_1RE0LA_1LD1RA_---1LG_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_26 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RF1LD_1RE0LC_1RF1RD_1RA1RB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_27 : ~halts (TM_from_str "1RB0RF_1LC1RF_0LE1RD_1RA0RB_1LA0LD_0LC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_28 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1RF_0LB---_0RG1LB_1RA1RB_0RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3507_29 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RD_0LA1RG_1LF0LA_1RC0LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
