(* RRBA7_507.v — 19 machine-checked BB(7) RRBA proofs (shard 507) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_507_00 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD0RF_0RE---_1LE0LA_1RA1RF_0RC0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_01 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_1LC0LE_0LF0LE_0RG1LF_1RG1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_02 : ~halts (TM_from_str "1RB1LD_0LC1LE_1LB0LD_1LA1RG_1RE1RF_1LC0RF_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_03 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RE_1LB1LE_0LF0RC_0RC---_0LA0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_04 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RE_0LA1LC_0RF0LB_---0RG_1RG0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_05 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RC_0RG1LE_0LD1LF_1LC0RD_0RC0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_06 : ~halts (TM_from_str "1RB---_1LC0RD_0LG1LA_1LE1RD_0RB1LF_1LB0LE_1RG0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_07 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RB_0RB0LE_1LA0LF_0LC---_0LD1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1LD_1LE1LA_1LF0LC_1RA0LG_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_09 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LC1LA_0RB1LE_0LD0LF_1LA1LG_---1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_1RA0LB_1LF1RC_1RF1RG_1LA0RA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_11 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_1LF0LC_1RF0LB_1RF0RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_12 : ~halts (TM_from_str "1RB1RC_0RC0RA_1LD0LG_1LE1LC_1LF0LE_0LA---_0RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_13 : ~halts (TM_from_str "1RB0LF_0RC1LG_1RD1LC_0LE1RG_---1LF_1LB0RA_0LA0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_14 : ~halts (TM_from_str "1RB0LG_1RC1LD_0LB1RF_0LF1LE_0LA0LC_0RE0RB_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_15 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD0RF_---1LE_1RG1LB_0RG1LF_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_16 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RD_1LA1RE_1RC0LF_1LC1LA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_17 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD1RA_1LE---_0RC1RF_0RD1LG_0RE0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_507_18 : ~halts (TM_from_str "1RB0LD_1RC1RA_0LD1RG_0LE1LA_1RF0LF_0RE0RB_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
