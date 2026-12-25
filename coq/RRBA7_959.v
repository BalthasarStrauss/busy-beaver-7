(* RRBA7_959.v — 30 machine-checked BB(7) RRBA proofs (shard 959) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_959_00 : ~halts (TM_from_str "1RB0LF_0LC1LC_0LD1RD_0RE1RE_1LA1RA_---1LG_0RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA0LD_0LB1LG_0RE0RA_1RB1LD_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_02 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0LG_1LE0RB_1RA---_1RE1LC_1LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_03 : ~halts (TM_from_str "1RB0RD_0LC1RA_1LF1LD_0RB1LE_0LD0LG_1RF0RB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_04 : ~halts (TM_from_str "1RB1LB_0LC1RD_0LG1LA_1RA0LE_---0RF_0RA1LD_0RF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_05 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LG0RA_1LE---_1LF0RB_1RC0LC_1LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_06 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RD1LB_1RE1LG_---1LC_1LG0LE_1RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_0LB0RF_---0RF_1RD1LG_0LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_08 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1LE1LF_1RD0LG_1LE1RG_0LC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_09 : ~halts (TM_from_str "1RB---_1RC1RD_0RD1RA_1LE0LF_1LB0LF_0RB1LG_0RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_10 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD0RG_0LE1RC_1LE0LF_1LA0LB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_11 : ~halts (TM_from_str "1RB0RF_1LB1RC_0RE1LD_1RF0LC_1RA---_1RG1RD_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1LF_1LF---_1LG0LC_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_13 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RF1RD_1RA0LE_0RC1LD_---0RA_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_14 : ~halts (TM_from_str "1RB1RF_1RC1RG_1RD---_1LE0RA_0RC1LF_1RA0LE_0LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_15 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD---_0LE0RA_1LF1RE_0RC1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_16 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD1LA_1LE1RG_0LB1LC_1LA1RA_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_17 : ~halts (TM_from_str "1RB0RE_0RC1LG_1RD0LE_1LE0LD_1RA1LF_1LA---_0LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_18 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LD0RF_1LE1LB_0LA0LG_0LB1RE_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_19 : ~halts (TM_from_str "1RB1RD_1LC0LF_0RG0LD_1RE0LF_1RA1LA_---1LC_0RA1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_20 : ~halts (TM_from_str "1RB0LD_0RC1LB_0RD0RA_1LE1RG_0LF0RC_1LC1LA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_21 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD1RE_0LE---_1LF0RD_0RG1LA_1RG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_22 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LB_1LB1LB_---1RF_0LG1RB_0LC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_23 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1RA_1LB1LE_0LF1RG_0RD---_0RB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_24 : ~halts (TM_from_str "1RB1LG_1RC1LC_1LD0RE_0LE1LB_1LB1RF_0LA1RC_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_25 : ~halts (TM_from_str "1RB1RD_0RC1LE_1LD1RG_1LE1RE_1RA0LF_0RG1LB_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_26 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0RA_1RA0LE_0RB1LD_0LG---_1LE1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_27 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA1LD_1LB1LF_0LD0LB_0LG---_0LB1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_28 : ~halts (TM_from_str "1RB0LC_1LA---_1LD1LG_0RD1LE_1RF0LG_0LB1RG_1LC0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_959_29 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_1RE---_1LF1RG_0RE1LA_0LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
