(* RRBA7_129.v — 30 machine-checked BB(7) RRBA proofs (shard 129) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_129_00 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RB_0RD0LA_1RB0LG_---1LB_0RG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_01 : ~halts (TM_from_str "1RB1LF_0LC1LB_1RC0RD_1RE0RD_0LB0LA_1LG---_0RD1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_02 : ~halts (TM_from_str "1RB1LF_0RC0RC_1LD1RC_1LE1LA_0LG1RC_0RB0LD_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_03 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_1RB0RA_0LC1RG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RA0LD_1LA0LF_1RB0RA_0LC1RG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_05 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1RD_1RG1RE_1LF0LF_0RC0LA_1LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_06 : ~halts (TM_from_str "1RB1LG_1LC1RF_---0LD_0RE0RF_0RD0RB_1LG1RB_1LA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_07 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RA0LD_0RD1LE_1LB0LC_1LG1RF_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_08 : ~halts (TM_from_str "1RB1RA_1LC0RG_---1LD_1LE1LF_1RE0RA_0RE1LB_0LD0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_09 : ~halts (TM_from_str "1RB1RA_1LC1LA_0RG0LD_1LE1LF_1RE0RA_0RE0LC_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_10 : ~halts (TM_from_str "1RB1RA_1LC1LF_0RD1LD_1LC1LE_1RF0LG_---0RA_1LF0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_11 : ~halts (TM_from_str "1RB1RA_1RC1RE_1LD---_1LA1LE_0RA0LF_1RD0LG_0RG0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_12 : ~halts (TM_from_str "1RB1RB_0LC1RE_---1LD_0LE1LF_0RF0RA_1LG0LB_1RA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_13 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RA0LD_0RE1LC_1RF---_1LD0RA_0LG1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_14 : ~halts (TM_from_str "1RB1RC_1LC0LF_0RE1RD_---1RE_1LB0RA_1LC0LG_1LF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_15 : ~halts (TM_from_str "1RB1RD_0RC0LE_0RD1LG_1LE1RA_0LF1LC_1LC---_1RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_16 : ~halts (TM_from_str "1RB1RE_1LC---_0RF0LD_0RD1RE_1LF1RA_1RD1LG_0LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_17 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE1LD_1RB1LB_0LF1RB_1LD1LG_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_18 : ~halts (TM_from_str "1RB1RE_1LC1LB_---0LD_0RE1LD_1RA0LF_0LG1LC_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_19 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RB1LD_1RD0RA_0LF0RD_1LD1LG_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_20 : ~halts (TM_from_str "1RB1RE_1LC1RA_---1LD_0RE0LB_0RA0LF_0LD1LG_1LA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_21 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RD1LB_0RE1RD_1RA0RG_0LC0LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_22 : ~halts (TM_from_str "1RB1RF_1LC0LG_1RD0LD_0RE0LA_1RA1LA_0RC0RG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_23 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD1LB_---1RE_1RA0LF_1LG0RA_1LD1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_24 : ~halts (TM_from_str "1RB1RG_0RC1LB_1LD1LE_1RE---_0RA1LF_1RA0LC_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_25 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LA0LF_---0LE_1RF1LC_0RG0LD_1RA0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_26 : ~halts (TM_from_str "1RB1RG_1LB1RC_1RA0LD_0RB1LE_1RB0LF_1RD1LD_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_27 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RA_0RC0LE_0LD0LF_1LG---_0LB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_28 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD1RF_1LE0RA_0RD1LB_1RG---_1LG0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_129_29 : ~halts (TM_from_str "1RB0LB_1RC0RE_1RD0LF_1LB0RC_1RG1LD_1LC1LA_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
