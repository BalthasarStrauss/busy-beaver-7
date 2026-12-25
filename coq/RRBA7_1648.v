(* RRBA7_1648.v — 24 machine-checked BB(7) RRBA proofs (shard 1648) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1648_00 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LA0RD_1LB0LC_1RC1RF_1RE1RG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_01 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RF_0RE1LA_1RE0RB_1LF1RG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_0RG0LD_1LA1LF_1RC1RB_1LD1LA_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_03 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD1RB_1RE0LG_1RF0LC_1LA---_1LB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_04 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD1RB_0LE1LF_---1RC_0LA0LG_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_0RE1LE_1RD0LC_1LG---_1LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_06 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_0LE0LG_0RF---_1RG0RG_0RB1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_07 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0LF_1RE1RB_1LF---_0RA0LB_0LG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_08 : ~halts (TM_from_str "1RB0LF_0LC1RF_1LG0LD_1LE1LF_1RB1LA_1LD0RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_09 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RA_1LB---_0RE1LF_1LG0LE_1RG0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_10 : ~halts (TM_from_str "1RB1RF_1RC0RG_1RD0RA_1LE---_0RB1LF_1RA0LE_0LC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_11 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0RB_1LB1RG_0LF1LC_1LB0LB_1RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_12 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RG_0RE1LA_1RF---_0LD0RB_1LD0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_13 : ~halts (TM_from_str "1RB1RC_1RC1LF_1RD0LB_1RE1RA_0LC---_0RG1LC_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_14 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD1LB_0RE0LG_1LA1RB_0LE1RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_15 : ~halts (TM_from_str "1RB---_1RC0LG_0RD1LF_1LC1RE_1LC0RA_1RG0LC_1RD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_16 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD1RA_1LE1RG_0RD1LA_---1LE_0RC1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_17 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0RD_0LA1RG_1LF0LA_0LG0LG_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_18 : ~halts (TM_from_str "1RB---_1LC1LF_0LA1LD_1RE1LB_0LG1RF_1LB0RE_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_19 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LD1RG_0LE1LA_1RF0RD_0RE0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_20 : ~halts (TM_from_str "1RB1RF_0LC1RC_1LD1LA_1LE0RD_1RA0LG_1RA1RD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_21 : ~halts (TM_from_str "1RB---_1RC1RD_0LB0RG_1LE1RA_0RB1LF_1RG0LE_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_22 : ~halts (TM_from_str "1RB1LB_1LC0RG_1RE1LD_0LC1LF_0RE0RA_0LD0LE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1648_23 : ~halts (TM_from_str "1RB0LE_0LC0RF_---0LD_1RE0RA_1LA1LF_1LG1RC_1LE1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
