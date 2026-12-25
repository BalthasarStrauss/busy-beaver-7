(* RRBA7_655.v — 13 machine-checked BB(7) RRBA proofs (shard 655) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_655_00 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1LC0LB_1LF0LG_1RG1LB_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_655_01 : ~halts (TM_from_str "1RB1LF_1RC0LA_0LD1RE_1LC1LB_1RC0RG_---1LE_1LD0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_655_02 : ~halts (TM_from_str "1RB1RA_1LC1LB_0RA0LD_0RC1LE_1LF0LG_0LC---_1RD0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_655_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RG1LD_1LE1LA_0LF0RB_1LG---_1RE0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_655_04 : ~halts (TM_from_str "1RB---_1LC0LE_0LD0RD_1LE1RD_1RG1LF_0LA1LB_0RC1LG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_655_05 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RA0LD_1RE1LA_1RF0RG_1LB0RD_0LB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_655_06 : ~halts (TM_from_str "1RB0RF_1LC---_1RE0LD_0RE1LC_1RA1RC_1LB1RG_1RC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_655_07 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LE1RD_1LC0RD_1LB0LA_1RF0RC_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_655_08 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD1RG_1LB0LE_0LA1RF_0RC0RE_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_655_09 : ~halts (TM_from_str "1RB1LF_0RC0RE_1LD0RA_1LE0LB_1RA1LD_1RG0LA_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_655_10 : ~halts (TM_from_str "1RB0LC_1RC0RD_0LB1LF_1LE1RD_1RD1LF_0LG1LA_---0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_655_11 : ~halts (TM_from_str "1RB0RE_1LC1LA_1LF0LD_1RA0LB_0RE0RD_1RA0LG_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_655_12 : ~halts (TM_from_str "1RB0LD_1RC0LD_1LA0RE_1LF1LB_1RA1RG_0RD0RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
