(* RRBA7_404.v — 17 machine-checked BB(7) RRBA proofs (shard 404) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_404_00 : ~halts (TM_from_str "1RB0LB_1LC0RB_1LF0LD_1RD0RE_1RA---_0LC0LG_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RE0LD_1LA0LF_1RB0RA_0LC1RG_---0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_02 : ~halts (TM_from_str "1RB0RB_0RC1LF_1LD1RC_0LA1LE_0LD0LB_0LG1LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_03 : ~halts (TM_from_str "1RB0RC_0RC0LC_1LD0LE_1LB---_1RF1LG_1RA1RG_0RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_04 : ~halts (TM_from_str "1RB1LF_0LC1LD_1LB1LA_1RD0RE_---1RF_1RG0LE_1LC0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LC0LF_0RA1RE_0RE1RG_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_06 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LG_0RE0LA_0RA0LA_1RA0RA_---1LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_1RF0RE_0LC---_1RB0RG_1RB0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1RD1LE_1LF0LC_1LG---_1LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_09 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RB1RD_1RC0LE_0RF1LD_1RF0RC_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_10 : ~halts (TM_from_str "1RB1LF_0RC0RA_1RD1LG_1LE1RD_---1LF_0RD0LC_0RB0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_11 : ~halts (TM_from_str "1RB1RE_1RC1RA_1RD0RF_1LA---_1RG0LF_1LG1LE_1LF0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_12 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LB_1LE0RG_0RA0RC_0RG---_1RD1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_13 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD0LB_1LE0RD_1LF1LC_0LE0LA_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_14 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LE1LD_0LB1LF_1RF1LA_1RB---_0RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_15 : ~halts (TM_from_str "1RB0RD_1RC1LE_1LA0RB_1RA1LC_0LB0LF_0LD1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_404_16 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1RA_1LB1LE_0RF0RB_1LB1RE_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
