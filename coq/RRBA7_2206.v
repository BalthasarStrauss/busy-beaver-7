(* RRBA7_2206.v — 30 machine-checked BB(7) RRBA proofs (shard 2206) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_2206_00 : ~halts (TM_from_str "1RB---_1LC1RE_0RB1LD_0LC0LG_1LC0LF_1RF0RA_1LE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_01 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0LE_1LE0LA_1RA1LF_1LD1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_02 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0RA_0RE1RA_1LE0LF_1RG0LG_1LC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_03 : ~halts (TM_from_str "1RB1RG_1RC0RC_1LD0RA_0LF0LE_0RB0RD_1LB0LD_0LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_04 : ~halts (TM_from_str "1RB0RA_1RC1RG_0LD1RB_0LB0LE_1LA0RF_1LC---_1RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_05 : ~halts (TM_from_str "1RB1LC_0RC1RG_1LD0LA_1LE0RD_1LF1RA_0RG---_0LG0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_06 : ~halts (TM_from_str "1RB1LC_1LA1RB_0LD1LG_1RE0LF_0RD1LA_0RG---_0RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_07 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LG0LE_1LF1LA_0RE---_0RB0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_08 : ~halts (TM_from_str "1RB1LF_1RC0RC_1LD1RC_1LA1LE_0RB0LD_1RB0LG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_09 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RE_1LF1LC_0LD1RC_1LB0LA_1LF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_10 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LB1LD_1LA0LE_0RF---_1RG---_1LB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0LE1RF_0RE1RF_1LG1RB_0LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_12 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LD0RB_1RA1LE_---0LF_1LA0LG_1RD1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_13 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_0LA1LF_0RB0LG_0RA0LB_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_14 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_1LE0RA_0LD1LF_0LG---_1RB0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_15 : ~halts (TM_from_str "1RB0LG_0RC0LE_1RD0RD_1RE0RC_1LF0LB_1LA1LB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_16 : ~halts (TM_from_str "1RB0RA_1LC0RB_0RE0LD_0LB1LE_1LG0LF_1RA0LC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_17 : ~halts (TM_from_str "1RB0RB_0RC1RB_0LD1RE_1LE0LE_0RA1LF_0LG1LD_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_18 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD0LG_1RE0LF_1LF1RE_0LA1LB_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_19 : ~halts (TM_from_str "1RB0RD_1LC0RG_---1RD_1RA0LE_1LF1LE_0RA0LA_0LE1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RE0LD_0LB1LF_---0RF_0RB1RG_0RA0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_21 : ~halts (TM_from_str "1RB1LF_0LC1RE_0RC1RD_1LB1RF_---1LA_1LG0RD_1LA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_22 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0RF0LC_1RG---_0RC0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_23 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RA0LD_0RD1LE_0RF0LC_1LB1LF_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_24 : ~halts (TM_from_str "1RB1RE_1LC0LE_0RG1LD_1LE1RD_1RF1LB_0RD1RC_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_25 : ~halts (TM_from_str "1RB---_0LC0LF_1RG0RD_0RE1LG_1LF1RE_1LD1LB_0RG0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_26 : ~halts (TM_from_str "1RB---_0RC0LE_0RD0RF_1LD0LE_1RC1LE_0RA0RG_0LB1RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_27 : ~halts (TM_from_str "1RB---_0RC1RB_0LD0RA_1RC1LE_1RG0LF_1LC0LG_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_28 : ~halts (TM_from_str "1RB0LB_0RC0RE_0RD0RE_0RE---_1LF1RE_1LD1LG_0LA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_2206_29 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0LE1RG_0RF1LB_0RD1LG_1LE1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
