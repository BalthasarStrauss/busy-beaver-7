(* RRBA7_756.v — 30 machine-checked BB(7) RRBA proofs (shard 756) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_756_00 : ~halts (TM_from_str "1RB---_0LC1LE_1RD0RD_0RE1LG_1RF0LD_1LD1RE_0LA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_01 : ~halts (TM_from_str "1RB0LC_0LC1RA_0LF1LD_0LE1LG_0RF---_1RG0RG_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_02 : ~halts (TM_from_str "1RB0LC_0RC0RE_0LD1RB_1LA1LF_1RA0RB_0LE0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_03 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RA1LE_0LF1LC_0RB---_1RD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_04 : ~halts (TM_from_str "1RB0LD_1RC0RD_0LA0RE_1LC0LB_1LD1RF_1RG1RA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_05 : ~halts (TM_from_str "1RB0LE_0RC0LG_1RD1RC_1LA1RC_0RB1LF_0LD0LA_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_06 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RG_1LA0LE_0RB1LF_0RB0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_07 : ~halts (TM_from_str "1RB0LF_0LC0RE_1LD1LC_1LE---_0RF0LG_1RA0LE_1RF0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_08 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RF1LD_0RE1LE_1RA0LF_1RC0LD_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_09 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE1LD_1RE1LA_0LC1LF_1RF0RG_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_10 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RA_0LE0LD_0RB0LF_1RA1LG_0LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_11 : ~halts (TM_from_str "1RB0RB_0RC0LE_1LD1RC_1RB1LB_0LF1LF_0LA0RG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_12 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD1LC_0RA0LE_0LC1LD_0RG---_1RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_13 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LB_1RE1LE_0RF0LG_---1RA_0LG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_14 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0LB_1LE1RG_0RC0LF_0RE0LE_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_15 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_16 : ~halts (TM_from_str "1RB1LF_1LC1RE_0RD0LD_0LB0RE_1RA0LF_---0LG_0LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_17 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LD0LC_0RE0RA_0RF1RE_1LF1RG_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_18 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD1LE_1RE0RB_1LG0LF_---1LC_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_19 : ~halts (TM_from_str "1RB1RG_1LC1LF_---1LD_0LE1LF_1RA0LF_0LC1RG_0RD0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_20 : ~halts (TM_from_str "1RB---_0LC0LG_1LE1RD_0RB0RF_1RD1LC_0RG1RD_1LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_21 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0RC_1RE0RF_1RF1RD_1LG0LA_0LB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_22 : ~halts (TM_from_str "1RB---_1LC0RB_1LD1LA_0LC1LE_0LF0RF_0RG1RB_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_23 : ~halts (TM_from_str "1RB---_1LC0RD_0LG1LA_1LE1RD_0RB1LF_0LC0LE_0RA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_24 : ~halts (TM_from_str "1RB---_1LC1RF_0RB1LD_1LE0LC_0LC0LE_0RG1RB_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_25 : ~halts (TM_from_str "1RB0LD_1LC0RF_1RA0LD_1LE1LA_1RC0RF_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_26 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LB_0RE---_1RF1RA_0LG1LG_0RC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_27 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RB0LD_0RC0LC_1RA---_1RA0LG_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_28 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD1LA_1RG1LC_1RA0RB_0LG1LB_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_756_29 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1RF_0LE1LE_0RA1LF_1RG0LD_0RA1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
