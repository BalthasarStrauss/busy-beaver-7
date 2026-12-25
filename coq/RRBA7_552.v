(* RRBA7_552.v — 20 machine-checked BB(7) RRBA proofs (shard 552) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_552_00 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LD1RA_1LE0RB_1LF0LA_0RD0LG_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_01 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RB_0RD0LE_0RA1LF_0RD0LG_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_02 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RF_0LE1LF_0RE1RC_1LA0RC_0LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF1LD_1LE---_0LC0RB_1RB0LB_1LC0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_04 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_0LE1LF_1RC---_0LG1LA_0RD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_05 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RG1LD_1LE0RB_1RB0LF_1LC1LG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_06 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LE0RF_---0RD_0LA1LG_0LF1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_07 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_0LE1RC_0LA1LC_1LG1LE_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RE0LD_0LB0LG_0LD0RF_1RD1RC_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_09 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RE1LD_1LB0RG_---0RF_1RD1RC_0LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_10 : ~halts (TM_from_str "1RB0RA_0RC---_1LD1RA_0LE0LD_0RB0LF_1RA0LG_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_11 : ~halts (TM_from_str "1RB0RB_0RC1LC_1RD0LE_1LB1RC_0LA1LF_0LG1LB_1LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_12 : ~halts (TM_from_str "1RB1LB_1LC0RE_0LF0LD_1LA---_1LD1RB_0RF1RG_0RB0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_13 : ~halts (TM_from_str "1RB0RA_1LC1RD_0RE0LD_1RA1LE_0LG0RF_0RD0LB_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_14 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RG_1RF1LE_0RD1LA_---0RB_1LE0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_15 : ~halts (TM_from_str "1RB---_1LC1LE_0LD0LC_0RE1LF_0RA1RE_0LE0LG_0LC0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_16 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RE0LD_0LB0LF_0LA1RA_1RF1LD_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_17 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RD0LD_0RE1LE_1RA0LG_0LA0LC_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_18 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RE1LD_1RA0LC_1RF1LB_1RG0RA_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_552_19 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LF_1RA---_1LF0RB_1LG1LE_1LA1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
