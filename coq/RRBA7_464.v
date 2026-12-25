(* RRBA7_464.v — 12 machine-checked BB(7) RRBA proofs (shard 464) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_464_00 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RF1RB_---1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_464_01 : ~halts (TM_from_str "1RB0LE_1LC1LD_1LA0RD_1LG1RC_0LF---_0RF1RD_0RB1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_464_02 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD0RF_0RE0LE_0RB0LD_0LG---_1RA1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_464_03 : ~halts (TM_from_str "1RB1LG_0RC1LE_1RD1RC_1LB0LA_0LF0LB_---1LD_0LA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_464_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LG0LD_1LE1LF_1RA0LC_1LC1RF_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_464_05 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LB_0RA0LF_0LC0LD_1RA1LG_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_464_06 : ~halts (TM_from_str "1RB---_1LC1RG_0RB0LD_1LE1LG_0RF1LA_0LB0LC_1LD0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_464_07 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RC_0LA1LE_0LF0LB_0RB---_0LD1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_464_08 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD0RA_0LD1RE_1LF---_0RB1LG_1RA0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_464_09 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD1LF_1RE0LB_0LC1RF_1LC0RE_1RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_464_10 : ~halts (TM_from_str "1RB0RB_0LC1RD_1LE1LD_1LC1RE_0LF1LA_0RA1LG_---0LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_464_11 : ~halts (TM_from_str "1RB0LF_1RC1RA_1RD1RG_1RE---_1LF0RB_0RD1LA_1LF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
