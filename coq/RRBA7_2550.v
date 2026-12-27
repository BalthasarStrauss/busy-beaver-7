(* RRBA7_2550.v — 30 machine-checked BB(7) RRBA proofs (shard 2550) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2550_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RG_1RF1LA_0RD1LA_1LD0RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_01 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RG_1RF1LA_0RD1RC_1LD0RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_02 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA0LE_0RB1LF_1LG0LA_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RG1LD_1RE1LF_---1RC_1RC1LA_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_04 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RA_1LB---_1LG1LF_1RG0LE_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_05 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LA0RD_---1RE_0RF1RC_1LG1LG_0LF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_06 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1RA_1LB1LE_1LF1RG_1RC---_0RB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_07 : ~halts (TM_from_str "1RB1LE_1LC1RE_1LD1LB_1RE0RA_0LF0LD_1RA1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_08 : ~halts (TM_from_str "1RB1LE_1RC0LA_1RD1RF_1LA1RG_0RD1LB_1LB1RB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_09 : ~halts (TM_from_str "1RB1LE_1RC0RD_0LB---_1RE1RG_1LF1RF_0RA1LG_1RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_10 : ~halts (TM_from_str "1RB1LE_1RC1LF_0RD0RA_1RE0RB_1LA0RF_1RG0LB_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_11 : ~halts (TM_from_str "1RB1LF_0RC1LD_0RD0LB_1RE1LA_1LE1RB_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA1LD_1LE1RF_1LC1LC_0LA0LG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_13 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD1RA_1LE1RB_0RG0LA_---0RB_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_14 : ~halts (TM_from_str "1RB1LG_0LC1RE_1LD1LC_1RE1LA_1LF0RB_1LC1LE_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_15 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0LD_1LB1LE_0LB0LF_0RF0LG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_16 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RA0LB_1RE0LE_1LF0RA_1LG0RD_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_17 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LB1LF_---0LE_1LC1LG_0RE0RA_0LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_18 : ~halts (TM_from_str "1RB1RB_0LC1RG_1LC0LD_1LE1LG_1LF1LA_0RA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_19 : ~halts (TM_from_str "1RB1RB_0RC---_1RD1RF_0LE1LE_0RA1LF_1RG0LD_0RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_20 : ~halts (TM_from_str "1RB1RB_1RC1RA_1RD0LF_1RE0LF_1LC0RG_0LE1LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_21 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD0RG_1LE1LC_1LB1LF_1RA---_0LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_22 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD1RF_1RA0LE_0RA0LF_0LD0RG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_23 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RA1LD_0RF0RB_1LC1RD_1LE1RG_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_24 : ~halts (TM_from_str "1RB1RC_1LA0RD_1LB0LB_1RE1LG_0RF1RC_1RG0LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_25 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_0LF1RF_1RG0LA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_26 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RF_1RG0LA_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_27 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RA0LD_0RA1LC_1LF1RG_1RF1LD_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_28 : ~halts (TM_from_str "1RB1RC_1LA1RE_0LC0LD_0LG0RE_1RF---_1LC1RA_0LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2550_29 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RA0LD_0RE1LC_1RE0RA_1LG---_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
