(* RRBA7_445.v — 11 machine-checked BB(7) RRBA proofs (shard 445) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_445_00 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD0LD_0RG0LE_1LF1LE_1LC0RA_---1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_445_01 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RD1RC_1LE0RC_1LF---_0LB1LG_1RF0LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_445_02 : ~halts (TM_from_str "1RB---_1LC0RC_0LF0LD_0RE0RA_0LB1RD_0LG0RD_1RG1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_445_03 : ~halts (TM_from_str "1RB1LB_0RC1LF_0RD0RE_1LE---_1LA1RE_1LG0LA_1LB1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_445_04 : ~halts (TM_from_str "1RB1RA_1RC1RA_1LD0LF_0RE0LD_1RA0RG_---1LC_1LE1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_445_05 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LD1LC_1RE0LG_0LC1LF_---0RA_1RA0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_445_06 : ~halts (TM_from_str "1RB0LB_1RC1RA_0LD0RG_1LE0RC_0LF0LC_0RA1LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_445_07 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LE0RD_0LG0RB_0LF---_0RA1LD_0LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_445_08 : ~halts (TM_from_str "1RB0RF_0LC1RE_0LD1LB_1LE0RG_0RA0RC_0RG---_1RD1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_445_09 : ~halts (TM_from_str "1RB1RF_0RC1RD_1RD---_1LE0RA_0LG1LF_1RA0LE_1RB1RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_445_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD1LB_1LE0LA_1RF0LA_0LE1RB_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
