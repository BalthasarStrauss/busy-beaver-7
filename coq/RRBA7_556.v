(* RRBA7_556.v — 11 machine-checked BB(7) RRBA proofs (shard 556) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_556_00 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RC_1LE1LF_0LA1RB_0LB0LD_---1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_556_01 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_0LB0LA_0RF0RE_1RB0RG_0LG1RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_556_02 : ~halts (TM_from_str "1RB---_0RC1LB_0LD1RF_1RC1LE_0LA1LD_1RG0LB_0RE1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_556_03 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LD0RF_0RE1LA_1RC---_0LB1RG_1RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_556_04 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RA1LD_1RA0LG_0LC0LF_0RC1LC_---0RC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_556_05 : ~halts (TM_from_str "1RB0RB_1LC1RG_0RD0LD_1LE0RG_1RE1LF_---1LC_0LD1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_556_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_1LE0LF_0RB1RG_0LC0LE_---1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_556_07 : ~halts (TM_from_str "1RB1LD_0LC0LA_---0LD_1RE0RG_0RF1LB_1LE1RF_0RF1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_556_08 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA1LD_1RE1LF_1LF1RF_1RA0LC_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_556_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD1LF_1LE1RG_1LA1RA_0RD0RA_0RE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_556_10 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RB1LD_1RE0LF_---1LB_1LG1RA_1LG0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
