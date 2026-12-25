(* RRBA7_332.v — 13 machine-checked BB(7) RRBA proofs (shard 332) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_332_00 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LC0LA_1LE1RC_1RF---_1LG1LF_0RB0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_332_01 : ~halts (TM_from_str "1RB0RG_0LC1LC_1LD1LB_1RE0RA_1RA0LF_---1RD_0LB1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_332_02 : ~halts (TM_from_str "1RB1LB_1LC0LE_---0RD_1LE1RD_0LG1LF_0LG1LB_1RG0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_332_03 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RA_1LE0RD_1LG0LB_1RA0RC_0LE0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_332_04 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0LB_1RE1RC_1LF1LB_1RB1LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_332_05 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RF0LD_1LA1LF_1RC1RG_1RB0LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_332_06 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RF0LD_1RA0LE_1RD1LC_0RD1RC_1RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_332_07 : ~halts (TM_from_str "1RB0RG_1RC1RE_1RD0LE_1LE0LB_1RA0LF_0RF1LC_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_332_08 : ~halts (TM_from_str "1RB0RG_1LC0RD_1RA1LD_1RE0LB_1LD0LF_---1LG_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_332_09 : ~halts (TM_from_str "1RB0RD_0RC1LB_0RD1RE_1LE---_1LF1RG_0LB0LA_1RC0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_332_10 : ~halts (TM_from_str "1RB---_1LC0RF_0LE1LD_0LB1LA_1RA1LG_0RG1LB_0RD0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_332_11 : ~halts (TM_from_str "1RB---_1LC0RE_1LA1LD_1LB0LA_1RG1RF_1LG0RE_1LD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_332_12 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD1RA_1LB1RF_1RD1LF_0RD0RG_---0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
