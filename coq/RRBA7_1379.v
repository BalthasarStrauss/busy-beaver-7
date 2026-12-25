(* RRBA7_1379.v — 30 machine-checked BB(7) RRBA proofs (shard 1379) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1379_00 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_0RC0LE_0LF0LE_0RG1LF_1RG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_01 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD0RC_0RF0LE_1LF0LB_0RB0LA_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_02 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0LC_1LE0LF_0RF0RD_0LC0RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_03 : ~halts (TM_from_str "1RB---_0RC0RG_0LD0RA_1LE0RE_1RC0LF_0LB0LC_1LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_04 : ~halts (TM_from_str "1RB0LE_1RC1LC_0LD0RF_1LA1RD_1LB0LF_0LG0RB_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_05 : ~halts (TM_from_str "1RB1LC_0LA1RF_0LD---_1LE1LF_0RB1RB_1LG0RE_0LE1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LA0LF_0RA0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_07 : ~halts (TM_from_str "1RB1RA_0RC0RG_0RD1RA_1LD1LE_1RF0LF_1LB0LF_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_08 : ~halts (TM_from_str "1RB---_0LC1LF_1LD0RB_0LE0LD_1RE0RC_1RG1RC_1RA0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_09 : ~halts (TM_from_str "1RB---_1LC0RB_1LE1LD_1RB1LG_0LC0LF_1RG0RD_1RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_10 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1RE1RA_1LF0RD_0RE0LG_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_11 : ~halts (TM_from_str "1RB0LE_0RC0LD_0RD1RC_1LD0LA_1LF0RE_0LB0LG_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_12 : ~halts (TM_from_str "1RB0LE_0RC1LG_0RD---_1LE0RD_1RF0LB_1LE1RD_1LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_13 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD1RD_1RA0LE_---1LB_0RG1LE_0RG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_14 : ~halts (TM_from_str "1RB0LG_1LC1RC_0LF1LD_1LA0RE_1LC1RD_0RF1RE_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_15 : ~halts (TM_from_str "1RB0RA_1LC1LC_---1LD_0RE1LF_1LG0RD_1RE0LG_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_16 : ~halts (TM_from_str "1RB0RA_1LC1RE_1RA0LD_0LB0LG_1RA1RF_1LG---_0RE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_17 : ~halts (TM_from_str "1RB0RC_0LC1RG_---1RD_1LE0RD_1LG1LF_1RD0LC_0LE1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_18 : ~halts (TM_from_str "1RB0RD_1RC1LG_1LC0LA_0RE1LE_1LF1RE_---1LG_1LD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_19 : ~halts (TM_from_str "1RB---_0RC1LF_1LB0RD_0RE1RD_1LC1LE_1RE0LG_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_20 : ~halts (TM_from_str "1RB---_1LC1RB_1RF1LD_1LA1LE_1LF0LC_0RB0LG_0RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_21 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LB1RA_0LE0RC_0RB1LF_1LB0LG_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_22 : ~halts (TM_from_str "1RB0LC_0LA1RE_1RD1LD_1LE0LF_1LA0RE_1LG0LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_23 : ~halts (TM_from_str "1RB0LC_1RC1LB_1RD1LG_0LE1LD_0RF1LE_---1RA_0LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_24 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD1RA_1RE0RG_1LF0RA_1LB1LE_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_25 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RC1RB_1LE1RD_1LC1LF_1LG1LA_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_26 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RA0LG_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_27 : ~halts (TM_from_str "1RB0LG_0RC1LB_1LD1RF_0LE1LF_0RE1RC_1LA0RC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_28 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0RA0LF_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1379_29 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_1RB1RB_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
