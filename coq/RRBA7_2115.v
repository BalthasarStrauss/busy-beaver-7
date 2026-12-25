(* RRBA7_2115.v — 30 machine-checked BB(7) RRBA proofs (shard 2115) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2115_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LC1LD_1LA0RE_1LC1RD_0LG---_0RG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_01 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD1RF_1LD1LE_0LA---_0RB0LD_1LB0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_02 : ~halts (TM_from_str "1RB0RA_0RC1LE_1LD0RF_0LA---_1LG0LB_1LB1RF_1RC0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_03 : ~halts (TM_from_str "1RB0RC_0RC0LG_0RD0LB_1LE1RD_1LC1LF_0LA0LE_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_04 : ~halts (TM_from_str "1RB0RD_0RC1RA_1RD1LF_1LE1RD_0RA1LC_1LG0LE_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_05 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LC_1LE1LG_0RA1RB_0LE0RF_---0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_06 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LE1LD_1LB0LC_1RF1RA_---1RE_0RC1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_07 : ~halts (TM_from_str "1RB1LA_0LB0RC_1RD0RD_0RE1RD_1LE0LF_0LA0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_08 : ~halts (TM_from_str "1RB1LB_0RC1LE_0LD0RF_1LB1LG_1LD0LA_1LA1RF_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_09 : ~halts (TM_from_str "1RB1LE_1LC1RF_0RA0LD_0RD0RB_1LA0LG_1LE1RB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_10 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RA_0RE0LG_1LE1RC_1LG0RF_1RD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_11 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RB_1RE0LF_1LB0LE_0LA1LB_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_12 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LE1LD_1RB1LG_0LC1LF_1RF0RA_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA0LB_1LE---_1LG1RF_1RA0RG_0LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_14 : ~halts (TM_from_str "1RB1RD_1LC0RG_---0LD_1LE0LF_1RF1LB_0RF1RA_1LD1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_15 : ~halts (TM_from_str "1RB1RE_0RC1RC_1LD1RG_0RB1LE_1RA0LF_0RG0LD_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_16 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RA0LD_1LE0RF_0LC0LE_0RB0LE_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_17 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD0LC_0RE0LF_0RF---_1LB0RA_0RF1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_18 : ~halts (TM_from_str "1RB---_0RC1RC_1LD1RB_1LB1LE_0LG1LF_0LE0LD_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_19 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RA_0RB0LG_0RF0LF_1RC0LC_0LD0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_20 : ~halts (TM_from_str "1RB---_1LC0LD_1LD1RC_0RF1LE_0LD1LB_0RC0RG_0RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_21 : ~halts (TM_from_str "1RB---_1LC0RD_1LE1LA_1LF0RB_1LF0RC_0LB1LG_1RE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_22 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RA_1RF0LE_0LD0RG_1RG1LE_0LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_23 : ~halts (TM_from_str "1RB0LC_1LB1RA_0RA1LD_1LE1LG_0LF---_1RC0RC_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_24 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_0LE---_0RF0RG_0RE1RE_1LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_25 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_0LE1LG_0RF---_1RC0RC_0LF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_26 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RE_1LB1LE_0LF0RE_0RC---_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_27 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RB_1LG1LE_1LF0LA_1LB0RF_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_28 : ~halts (TM_from_str "1RB0LE_1LB0LC_1LD1LC_0RA0RD_1LF1LD_1LG---_1RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2115_29 : ~halts (TM_from_str "1RB0LE_1RC0RA_0LD1RA_---1LA_0LB1LF_0LC1LG_0RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
