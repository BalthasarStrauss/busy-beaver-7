(* RRBA7_2901.v — 30 machine-checked BB(7) RRBA proofs (shard 2901) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2901_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RD_1LA0LB_0LD1RA_0RA1RG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LA0RB_1RC1RG_1LB1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_02 : ~halts (TM_from_str "1RB0RB_0RC1RE_1LC1LD_1LA1LF_1RC1RF_1RA0LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_03 : ~halts (TM_from_str "1RB0RD_1LC1RB_0LF0LD_1LE0LC_1RA0RG_1RD1RE_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_04 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RE0LD_1LB1RC_1LG0RA_1RE---_0LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_05 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RG0RE_0LB0LF_1RA---_---0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_06 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RF1RD_1RC0LE_0RA1RF_0LA1RG_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_07 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD1RA_1LB0RE_1RB1RD_1LC1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_08 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RE1LD_1RA0LC_1RF1LB_1RG0RA_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_09 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RE0LD_0LB1LD_0LA1RA_1RG0RB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_10 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD0LF_1RE1RB_1LF---_0RA0LB_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LA1LD_1RE0LC_1RF1RD_1LA1RB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_12 : ~halts (TM_from_str "1RB---_0LC0LG_1LF1LD_1RE1LE_1LC0RB_1LA0LD_0RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_13 : ~halts (TM_from_str "1RB---_1LB1RC_0LF1RD_1LE0RC_1LF1LD_1LG0LA_0RD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_14 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LF_1RE0LG_1RF0RA_1LF1LC_0RD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_15 : ~halts (TM_from_str "1RB0LB_1RC1RD_0LD0RF_1RA0LE_1LF1LD_1RC1LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_16 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RG_0RE1LA_1RF---_0RB0LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_17 : ~halts (TM_from_str "1RB0LE_1LC0RE_---0LD_1LA1LG_1RE1LF_0LB1RG_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_18 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_0LA1LA_0RF1LA_1RF0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_19 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RD_0RE---_1LA1RA_0LB1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_20 : ~halts (TM_from_str "1RB0LF_1RC1RA_0LD1RG_1RE1RD_0LA0RB_0RD1LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_21 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LC0LD_1LA1LE_1LD0RB_0RD1LG_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_22 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD1RF_1RF0LE_0RE1LB_1RA0LB_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_23 : ~halts (TM_from_str "1RB1LD_0RC1LA_1LA0RE_0LA1LC_---1RF_0LG0RC_1LC1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_24 : ~halts (TM_from_str "1RB1RD_0LC0RG_1RF1LD_1RA0LE_0RC1LD_---0RA_1LG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_25 : ~halts (TM_from_str "1RB1RF_1LB1LC_1LD1LF_1RE0RE_0RB1RA_1RD0LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_26 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB1LE_1LC0LD_0RA1RF_---0RA_0RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_27 : ~halts (TM_from_str "1RB---_1LC1LC_0RG1LD_1RE0LB_1RA1RF_1LD1RD_0RF1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_28 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RF_1LE1LB_0LA1LF_0LB1RG_0LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2901_29 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RF_0LE1LE_0RA1LF_1RG0LD_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
