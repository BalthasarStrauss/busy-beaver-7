(* RRBA7_1957.v — 30 machine-checked BB(7) RRBA proofs (shard 1957) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_1957_00 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LF1LD_1RA0RA_1LB1RC_0LD1LG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_01 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA1LD_1LE0RA_0RF0LB_---1RG_1LB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_02 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LG0LD_1RA1RC_1LF0RA_0RB0LC_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_03 : ~halts (TM_from_str "1RB---_0LC1LG_0LA1RD_1RE0LF_1LF0RC_0RD1LB_0LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_04 : ~halts (TM_from_str "1RB---_1RC0LD_1RD0LG_1LB0RE_1RF1RA_1LC0RC_1LF1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RB0LF_1RE0RB_1RB0LA_0RG1LE_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_06 : ~halts (TM_from_str "1RB0LE_0LC1RD_0RD1RC_1LA1RA_0LG1LF_0RC0LB_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_07 : ~halts (TM_from_str "1RB0LE_1LB0RC_0LA0RD_1LE1RD_0LF1LG_1RG---_1LC1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_0LE1RD_1LB1LA_1RC1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_09 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA0LD_0RC---_1LF0RB_1LG1LE_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_10 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD0LE_1LE---_0RA0LC_1RA0LG_1RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_11 : ~halts (TM_from_str "1RB0LF_1LC---_1LD0RC_1RE0RC_1LF1RD_1LB0LG_0RF1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_12 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RE1LD_1RE0LG_1RB0LA_0RC1LC_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_13 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RA1LD_0LE1LC_1LB---_0LD0LG_0RA1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_14 : ~halts (TM_from_str "1RB0RB_1RC1LG_1LD1LA_1LE1RD_---1LF_0LA0LB_0RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_15 : ~halts (TM_from_str "1RB0RB_1RC1RA_0RD1RE_1LB---_1LE0LF_1LA0LG_1RD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_16 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LB---_0LE0LB_1LD0LF_0LG1RG_1RA1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LC1LG_1LF---_1LA0RA_1LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_18 : ~halts (TM_from_str "1RB1LB_0RC1LD_0LD1RE_0RE1LF_1LD1RC_0LG0LA_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_19 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LA0RD_---0RE_1RF0LA_1LG1LG_0LB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_20 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RD_1LE0RA_0LG0LF_1RC1RF_1RF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_21 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD0LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_22 : ~halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0LC0LE_1RF0RG_1RD1LG_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_23 : ~halts (TM_from_str "1RB1LF_1LC1RG_---1LD_0LE1RB_0LF0LB_1LA0RG_1LD1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_1LB1LE_0LG0LF_0RA0LD_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_25 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_0RG1LE_0LG1LF_0LD---_0RB0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_26 : ~halts (TM_from_str "1RB1RC_1LA0RE_0LF0LD_1LB1LD_---0RF_1RA1RG_0RC1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_27 : ~halts (TM_from_str "1RB1RF_1LB1RC_0RD1RD_0RE1RA_0RB0LA_1LF0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_28 : ~halts (TM_from_str "1RB1RF_1LC0RC_1LF0LD_0LE---_1RC1LB_1RG0RB_1LF0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_1957_29 : ~halts (TM_from_str "1RB---_0LC1RE_---1LD_0LE1LF_0RF0RA_0LG0LB_1RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
