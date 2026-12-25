(* RRBA7_2114.v — 30 machine-checked BB(7) RRBA proofs (shard 2114) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2114_00 : ~halts (TM_from_str "1RB---_0LC0RB_0LF1LD_1RE1RG_1LF1RD_0RE0LB_1RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_01 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0LG_1RE0RA_1LF1RD_0LD0LG_0RD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_02 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RB0LD_1LB0LC_---0LF_1RF1RG_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_03 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1LE1RD_0LA1RC_0RA0LG_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_04 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1LB1RF_0RA1LF_0LA1RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LB_1LF0LG_1RF1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_06 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_0RE0RB_1RF---_1RF0RB_1RA0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_07 : ~halts (TM_from_str "1RB1RC_1LC0LE_1LD1RA_0RC1LB_0LF1LF_0RG0RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_08 : ~halts (TM_from_str "1RB---_0RC0LC_0RD0LB_1LC1RE_1RF0LG_1RD0LE_1LA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0LE1RG_0RF1LB_0RD1LC_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_10 : ~halts (TM_from_str "1RB0LD_1RC0LC_0LD0RA_1LF1LE_1LD0LB_1LG1LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_11 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RG1LD_1RE1LA_1RA1RE_0RB0LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_12 : ~halts (TM_from_str "1RB0RC_0RC1RA_1LD0RG_0LE---_1LG0LF_1LD1LE_1LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_13 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RA1LD_1LB0LC_1RA0LF_1RC---_1LE1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_14 : ~halts (TM_from_str "1RB1LA_1LC0RC_0LA0RD_0RE1RD_1LE0LF_0LA0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_15 : ~halts (TM_from_str "1RB1RC_1LA0RE_1RG1RD_1LE0RD_0RC0LF_0LE1LB_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_16 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RB1LA_1RE1RB_1RF0LE_0LA1RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_17 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RE_1LB1LE_0LF0RC_0RB---_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_18 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD1RA_1RE1RG_1LF0RA_1LB1LE_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_19 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LC0LD_1RC1LA_0RA1LF_0LG1LA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_20 : ~halts (TM_from_str "1RB0LG_1RC1LD_0LD1RE_0LA1LB_---0RF_0RC0LD_1RA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_21 : ~halts (TM_from_str "1RB0RG_1LC1RG_---1LD_0LE1LE_0RF0LB_0RG0LA_1LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_22 : ~halts (TM_from_str "1RB1LB_1LC---_1LD0RC_1RE0LF_1LA1RC_1RB1LG_0LD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_23 : ~halts (TM_from_str "1RB1LC_0LA1RC_0RD---_1RD0RE_1LF1RE_1LD1LG_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_24 : ~halts (TM_from_str "1RB1LD_0LC---_0RC1RD_1LE1RF_1LE1LF_1LG0RD_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_25 : ~halts (TM_from_str "1RB1LE_1RC1LG_0LD0RB_0LF1LA_0LC---_0RF0LA_0LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_26 : ~halts (TM_from_str "1RB1RA_1LC1LD_---0RD_0RA1LE_1LD0LF_1LG0LD_1RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_27 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RB0LD_0LB0LC_0RF1RC_1RG---_1RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_28 : ~halts (TM_from_str "1RB---_0RC1LC_1RD0LE_1LB1RD_0LG1LF_0LA1LB_1RB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2114_29 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LE0RD_1LF1RC_0LG1LD_1RD0LE_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
