(* RRBA7_2389.v — 30 machine-checked BB(7) RRBA proofs (shard 2389) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2389_00 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0LF_1LE0RF_1LA0LF_0LG0RE_0RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_01 : ~halts (TM_from_str "1RB---_1LC0RB_1RG0LD_0RE1LC_0RF1RA_1LB1RD_1RE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_02 : ~halts (TM_from_str "1RB---_1LC0RE_1LD1LB_1RC0LG_0LC0LF_0RA1LC_1RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_1LE0LG_0RB0LC_0LD1RB_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_04 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_1LE1LF_0RB1LA_1LD0RG_0LB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_05 : ~halts (TM_from_str "1RB---_1LC1RG_0LC0LD_0LE0RA_0LF1LG_1RD1RA_1RF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_06 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0LF_1RG0LE_0RE1LB_0LG1RD_1RF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_07 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RE_0LA0LC_1RF0LE_1LB0RB_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_08 : ~halts (TM_from_str "1RB---_1RC0RC_1RD1RF_1LE0RG_0RA1LF_1RC0LE_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_09 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_0RF1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_10 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LF_1RE0LG_1RF0RA_1LF1LC_0RG1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_11 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF0LD_1LA0LD_1RA1LB_1RG0RC_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_12 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RF0LD_1LA1LB_1RA0RG_1LD0RC_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_13 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD1LD_0RE1LA_1RF0LB_0RG---_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LA_1RE1RG_1RA1RF_0LA---_1RD1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_15 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LA_1RA0RE_1RF1RG_1RA0LC_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_16 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LB0RE_1RF1RB_0LE0LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_17 : ~halts (TM_from_str "1RB0LC_1LC0LB_1RE1LD_1LE---_1RF0RC_0RA1LG_0LE0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_18 : ~halts (TM_from_str "1RB0LC_1LC0LE_1LA1RD_0RC0RB_0LF1RA_---1LG_1LB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_19 : ~halts (TM_from_str "1RB0LC_1LC1RE_1RE0LD_0RD1LA_1RF0LA_1RA0RG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_20 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RA_1LF0LE_0RA0RD_1LA1LG_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_21 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RD_1LE0RE_1RG1LF_0LA1RA_0RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_22 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RE1LA_1RF0RG_1LD0RB_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_23 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RF_0LE1LE_0RA1LF_1RG0LD_0RD1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_24 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA0RG_1LA1RA_1LC0LF_0RA0RE_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_25 : ~halts (TM_from_str "1RB0LE_0RC1RE_1RD0RG_1LB1RB_0RB1LF_0LA0LF_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_26 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RF1LB_1LF1LG_1RC0LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_27 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RG1LB_1LF---_1RG0LC_1RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_28 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RA0RD_1RG1LB_1LA1LF_1RC0LC_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2389_29 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_0RB0RB_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
