(* RRBA7_324.v — 11 machine-checked BB(7) RRBA proofs (shard 324) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_324_00 : ~halts (TM_from_str "1RB1LD_0RC1LF_1RD0RE_1LE0LA_1LA1RE_---0LG_0RB1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_324_01 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_0RG1LE_0LF0LA_0RA---_0RD0LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_324_02 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_0LF0LB_0RB---_1RC1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_324_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LB_1RA0LF_0LC0RC_1LA1LG_0LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_324_04 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_0LC1RC_0RA0RF_0RG1LE_1LG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_324_05 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0LD_1LB1LE_0LB0LF_0RF0LG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_324_06 : ~halts (TM_from_str "1RB1RC_1LC0LE_1LD0RA_1RF0LE_1LF1LG_1LC0RA_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_324_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1RC0LF_1LF1RB_1RA1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_324_08 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LB1RF_0RE1LA_1RE0RB_1LG---_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_324_09 : ~halts (TM_from_str "1RB0RE_1LC---_0RF1LD_1RE0LC_1RF1RD_1RA1RG_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_324_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA1LD_1RE0LC_1RF1RD_1RA1RB_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
