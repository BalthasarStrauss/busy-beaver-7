(* RRBA7_650.v — 10 machine-checked BB(7) RRBA proofs (shard 650) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL mir=False *)
Lemma rrba_650_00 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0RB_1LE0RE_1LF0LA_1LG0LD_1LC0LE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_650_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA1LD_1LB1LE_0LG0LF_0RA0LD_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_650_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_1LE1LF_0LC0RC_0RG1RB_0LD0RB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_650_03 : ~halts (TM_from_str "1RB---_1RC1LC_1LD0RE_0LB1LB_0RG0RF_0LC0LA_0LA0RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_650_04 : ~halts (TM_from_str "1RB0RF_0LC1LC_1LD1LB_1RE0RA_1RA1RE_0LB1RG_---1RD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_650_05 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD1RC_1RB1LE_0RA1LF_0LG0LD_0RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_650_06 : ~halts (TM_from_str "1RB1LB_1LC0RD_0LG1LA_1RA1RE_0LF0RC_0LA1LF_0RF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_650_07 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RE_1LC0LA_0RF0RG_1LF1RC_0RC0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_650_08 : ~halts (TM_from_str "1RB1RC_0RC1RD_1LD0LE_1RA0LE_0RG1LF_1LG0LD_1RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL mir=False *)
Lemma rrba_650_09 : ~halts (TM_from_str "1RB0RE_0LC0RD_1LF1LD_1RA1RF_1LC---_1RD0LG_0RA1LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 2000%N). vm_cast_no_check (eq_refl true). Qed.
