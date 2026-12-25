(* RRBA7_571.v — 20 machine-checked BB(7) RRBA proofs (shard 571) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_571_00 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LG_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_01 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_1LE1LF_1RA1LD_1RG0LA_0LA1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_02 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LD0RD_1RE0LB_1LA0RF_1RC1LA_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_03 : ~halts (TM_from_str "1RB0RA_0RC0LG_1RD0RD_1LE1RD_0LB1LF_0LA0LE_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_04 : ~halts (TM_from_str "1RB1LC_1LA0LF_1RD1LE_0RG0RC_0LB---_0LC0RD_1LF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_05 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD0LA_0LB1RE_0RA1RF_0RC0RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_06 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE1RD_1RA1RC_0RA1LF_---0LB_1RE0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_07 : ~halts (TM_from_str "1RB0RB_0RC---_1LD1RC_0LA1LE_1LB0LF_0RE1LG_0LF1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_08 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD1LD_0RE0RG_1LA1RE_0LC0LA_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_09 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RG_1LA0RG_0LF1LD_1RC1LE_0LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_10 : ~halts (TM_from_str "1RB1LC_1LC1RC_0RB1RD_1RG1LE_---1LF_0LB0LG_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_1LG0RE_0LB1RD_1LB0RF_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_12 : ~halts (TM_from_str "1RB1RG_1RC0LF_1RD0LF_0RE0RA_1LB---_1LA1LC_1RA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_13 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RE_1RC0LC_1RF1RA_1LB0RB_1LF1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_14 : ~halts (TM_from_str "1RB0LD_1LC1RA_1RA1LA_---1LE_0LG0LF_0RB1LF_1RF0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_15 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1RB_1RE1LE_1LF0RC_1LG1LD_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_16 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RG_1LA0LE_0RB1LF_1RF0LA_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_17 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1LB_1LE0RG_1LF0RG_1LA1LD_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_18 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA---_1LE1RA_0RD1LF_1RG0LE_1RB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_571_19 : ~halts (TM_from_str "1RB0RD_0LC1RG_1LC0LD_1LE1LG_1LF1LA_1LA---_1LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
