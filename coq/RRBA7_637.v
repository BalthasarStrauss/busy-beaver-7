(* RRBA7_637.v — 5 machine-checked BB(7) RRBA proofs (shard 637) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_637_00 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD0RC_0LD0LE_---0LF_1RG1LF_1RG1RA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_637_01 : ~halts (TM_from_str "1RB1RD_1LC1RF_0LD0LC_0RE0RB_1LF1RG_1RA1LA_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_637_02 : ~halts (TM_from_str "1RB1RG_0LC---_0RG1LD_1LE0LC_1LF0RA_1LC1RF_1LF1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_637_03 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RG0RD_0RB0LE_1LA1LE_1RC---_1LE1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_637_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD0LB_0RA0LD_1LD---_0RG0RD_1RB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
