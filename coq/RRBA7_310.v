(* RRBA7_310.v — 11 machine-checked BB(7) RRBA proofs (shard 310) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_310_00 : ~halts (TM_from_str "1RB1RF_1LC1LF_0RE0LD_1LC1LG_1LF1RE_1LB0RA_---0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_310_01 : ~halts (TM_from_str "1RB0RA_1LC1RC_1RE0LD_1RC1LF_0RG1RB_0LD0LE_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_310_02 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC1LE_1RE0RF_0LD1RB_---0RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_310_03 : ~halts (TM_from_str "1RB1LB_1LC0RF_1LD0LD_1RE1LA_1RC1RB_1LB0RG_---1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_310_04 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD1LA_1RE1RG_1LA1RA_0LD1LC_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_310_05 : ~halts (TM_from_str "1RB0RC_1LC0RE_0RA0LD_0LB0LG_1RB0RF_0LF1RE_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_310_06 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RB_0LE0LD_1RA1LF_0LD0RG_---0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_310_07 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RF1LD_1LA1LE_0LF0LC_0RA0RG_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_310_08 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RA1LE_1LF1LC_0LG---_1RD0RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_310_09 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LF1LA_0LA1RE_0LF1RB_1LG1LD_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_310_10 : ~halts (TM_from_str "1RB1RF_1LC1LE_0LF0LD_1RE1LG_0RA1LE_1RA0LE_---1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
