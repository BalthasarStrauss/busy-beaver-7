(* RRBA7_2558.v — 30 machine-checked BB(7) RRBA proofs (shard 2558) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2558_00 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA1RE_1LF1LB_0LF---_1RG0RG_1RA1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_01 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LB1RA_0RF1LE_1RD0LA_1RG---_0RB0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_02 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RF_0RE1LA_1RE0RB_1LG---_1LG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_03 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB0RF_0RE1LA_1RE0RB_1LG---_1LG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_04 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD1RE_0RE1LA_1LD1RF_1RG0RB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RE_1RC1LE_0RC0RG_1RA1RD_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_06 : ~halts (TM_from_str "1RB0LD_1RC1RG_0RD0RE_1LE0LF_1LA---_0RB0RD_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_07 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_0RC1LF_0LA0LG_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_08 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA1LD_1LC0RB_0RC1LF_0LA0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_09 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RE1RB_0RB1RA_1LG1LF_0RC0LA_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_10 : ~halts (TM_from_str "1RB0LE_1RC0LE_0RD0RF_1LA---_1LG1LB_1RA1RG_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_11 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LC1RD_1LE1RF_0RF1LA_1RG---_0LB0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_12 : ~halts (TM_from_str "1RB0LE_1RC1RA_0RD1RD_1LE0RF_1LF1LA_1RG1RD_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_13 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_0LA---_0RF1LA_1RF0RB_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_14 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD0RG_0LA0RB_0RF1LA_1RD---_1LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_15 : ~halts (TM_from_str "1RB0LE_1RC1RA_1RD1RG_1LA1LG_---1LF_0LD1LB_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_16 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA0RG_0RB1LF_1RF0LA_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_17 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RA_1LA1RG_0RB1LF_0LC0LA_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_18 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD---_0RE0LF_1LA1RA_0RC1LG_0RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_19 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RD_0RE1RE_0LA1RF_0RG1LB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_20 : ~halts (TM_from_str "1RB0LF_1RC1LC_1RD1RA_1LE0LF_0RG0LA_---1LE_1RA1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_21 : ~halts (TM_from_str "1RB0LF_1RC1RA_0RD0LA_1LE---_1LF1RG_0RE1LA_1RE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_22 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RG_1LE1RF_1LA1RA_0RE1LC_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_23 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RG_1LE1RF_1LA1RA_0RE1LC_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_24 : ~halts (TM_from_str "1RB0LF_1RC1RG_0RD0RE_1LD1RC_1LA1LE_---1LC_1LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_25 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RE_0RC1LA_0RF---_1RG1RA_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_26 : ~halts (TM_from_str "1RB0LG_1LC1LA_0LF1RD_0RC0RE_0RC0RB_1LB---_0LA0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_27 : ~halts (TM_from_str "1RB0RB_1RC1RE_1RD0LG_1LE1LF_1RA0LF_---0LG_1LA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_28 : ~halts (TM_from_str "1RB0RB_1RC1RG_0LD1LA_0RA1LE_---0LF_1LC1LG_1LF1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2558_29 : ~halts (TM_from_str "1RB0RD_1LC---_0LF1LD_1LE0RG_1LC1LF_1RD0RG_0LB1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
