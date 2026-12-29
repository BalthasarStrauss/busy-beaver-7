(* RRBA7_3441.v — 20 machine-checked BB(7) RRBA proofs (shard 3441) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_3441_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1RF_0LB0LD_0RC---_0RG0RA_1RC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_01 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RC_0LE0RF_1LC1LE_0LD1RA_1LF0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_02 : ~halts (TM_from_str "1RB0LC_0RC0LD_1RD0LF_1RE0RG_1LA1RC_1RC1LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_03 : ~halts (TM_from_str "1RB0LE_0RC0RF_1LD1RF_1LA0LB_1LD1LG_1RB1RD_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_04 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD---_1RD1LE_1LG0RF_1LA1RB_1LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_05 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RE1RD_0LG1LE_1LD1RF_0RA0RE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_06 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LA1LA_1RF1RE_1LF0RC_---0RG_1RA0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_07 : ~halts (TM_from_str "1RB1LD_1RC0LC_0LA1RA_1LE0RE_0LG1RF_0RB1LB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_08 : ~halts (TM_from_str "1RB0LE_1LC0RA_1LA0RD_1RG1LB_1LF0RD_1RG0LC_---1RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_09 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LD0LB_1LA0RF_1LD1RA_---1RG_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_10 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LF1LA_0LC1RE_0RF0RB_0LA1LG_1LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_11 : ~halts (TM_from_str "1RB1LG_1LC1LF_0LA1LD_1RE1LB_0LF1RF_1RC0RE_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_12 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RF1RD_1RA0LE_0RC1LD_---0RA_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_13 : ~halts (TM_from_str "1RB1RF_1LC1LG_---0RD_0RF1RE_1RF0LB_1LA1RD_0RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_14 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LF_1RE0LF_1RB1RC_0RE1LG_1LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_15 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LA0RD_0RA1RC_1LF---_1LB1LG_1RC1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_16 : ~halts (TM_from_str "1RB0LF_1RC1LA_1RD0LE_1LC0RC_1RA1RE_0RB1LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_17 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD1RG_1RB1RE_1LA0RE_---0LG_1LE1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_18 : ~halts (TM_from_str "1RB1LG_1LB0RC_0RF0RD_1LE1LA_1LF0RA_0LA0LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_3441_19 : ~halts (TM_from_str "1RB1RC_0LC0LG_1RG1RD_1RE---_1RF0RA_1LB0RG_1LE0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
