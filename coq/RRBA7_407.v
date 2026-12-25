(* RRBA7_407.v — 21 machine-checked BB(7) RRBA proofs (shard 407) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_407_00 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RB_1LD0LE_0LG1LA_1RB0LB_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_01 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD1RG_1LE0RB_0LA1LF_0LD---_0RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_02 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LD1RA_0RF0LE_0RB0LD_1LC1RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_03 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE0LD_0LB1RG_0RA0RE_1LE0RC_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_04 : ~halts (TM_from_str "1RB0LB_0RC1LE_1RD0RG_1LA1RC_---0LF_1LA1RG_1LF0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD---_0LE1RG_0RE1RF_1LG1RB_1LG1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_06 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LE0RF_---0LA_0LA1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_07 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_---1RB_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_08 : ~halts (TM_from_str "1RB0LG_1RC0LE_1LD1RA_1LB1RD_0LG0LF_0LA1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_09 : ~halts (TM_from_str "1RB0RA_1RC0RB_0RD0LE_1LE1RC_0LF0LA_---1LG_0LC1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_10 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_0LE0LF_---0RA_0LA1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_11 : ~halts (TM_from_str "1RB0RG_0RC0RA_0RD1LE_1LC1RD_0LF1LF_1LA0LC_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_12 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RE_0LE1RA_1RG1LF_0LA0LC_0LE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_13 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD1LA_0LE1RC_1LG0RF_0LB0RA_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_14 : ~halts (TM_from_str "1RB0LE_0RC0RB_0RD0LA_1LD0LA_1LF1LD_1LG---_1RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_15 : ~halts (TM_from_str "1RB0LB_0LC1RC_1RA1LD_1LE0RE_1LF1RG_1LC---_0RA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_16 : ~halts (TM_from_str "1RB1RF_0RC1RC_0RD0RA_1RE---_1LF0LC_1LG0LE_0RE0LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_17 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RE0RD_0RE---_0RF1LA_1LE1RF_0LD0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_18 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD0RA_1LE1LA_1RA0LF_0RB1LE_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_19 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RD_1RE1RC_1LB0LF_1LB1LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_407_20 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA1LD_1RE1LF_1LF1RF_1RA0LC_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
