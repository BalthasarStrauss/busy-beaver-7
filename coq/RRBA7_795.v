(* RRBA7_795.v — 27 machine-checked BB(7) RRBA proofs (shard 795) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_795_00 : ~halts (TM_from_str "1RB1LE_0RC0LE_1RD1RA_1LA0LF_0RD0LA_0LG---_0RG1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_01 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LF1LD_1RA0LE_---1RB_0LC1LG_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_02 : ~halts (TM_from_str "1RB1LF_0LC0LD_1LE0RD_1RC1RF_0RE0RA_0LB0RG_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LG_1LB0RE_1RF1RB_1LB0LC_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LF_1RD1RE_1LC1RE_0LG1LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_05 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RC1LD_1RE0LE_0RE1LA_0LG1LB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_06 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD1RG_0RF0LE_0RD0LD_1RA1LB_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1RD1LE_1LF0LC_1LC---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_08 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RC_1LG1LE_0LF1LA_1RB0RB_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_09 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD1RG_0LA1LF_1LD0RB_0LE---_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_10 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RE0LD_0RE1LF_0RA---_1LG0LC_1RB1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_11 : ~halts (TM_from_str "1RB1RF_0RC1LD_0RD0RA_1LE0RB_1LF---_0LG0LA_0LA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_12 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RB0LD_0LE0LF_1LA0LG_0RA0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_13 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LA0RD_1LE0RB_1LF1LD_1RE0LG_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_14 : ~halts (TM_from_str "1RB0LE_1RC1RA_0LD0RG_1LA0RC_0RF1RC_1RF0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_15 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LA0RD_1LB1RD_0LA1LF_1RA0LB_---0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_16 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_0RB1RE_0LF1RB_0RF1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_17 : ~halts (TM_from_str "1RB1RA_1RC0RB_0LD1RD_0RA0LE_1LG1LF_1LE1LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_18 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD1RF_1LB0RA_1LC1LG_1LD0LC_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_19 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LD0LB_1RE1LE_1RA0RE_1LG0RE_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_20 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA1RF_1LE1RB_0RC1LF_0RB0LG_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_21 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LD1LB_1RC1LG_0LF1RB_1LF0LC_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_22 : ~halts (TM_from_str "1RB1RD_0LC0RA_---1LD_0RE1RD_1LB1LF_1LG0LG_0RA1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_23 : ~halts (TM_from_str "1RB1LB_0LC---_1LE0RD_1LC1RG_1LF0LF_1RG1LC_0LA0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_24 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LF1LD_1LE0RB_1LC0RD_1LG---_1LA0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_25 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RF_1LA0RD_1LC1LB_1RA1RG_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_795_26 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RE_1RE0RG_1LF0LB_0RC1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
