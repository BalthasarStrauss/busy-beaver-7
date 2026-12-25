(* RRBA7_1393.v — 5 machine-checked BB(7) RRBA proofs (shard 1393) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1393_00 : ~halts (TM_from_str "1RB0LC_0RC1LE_0LD0RA_1LB0LF_0RD1RC_1LA1LG_1LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1393_01 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD0LC_1LE0RF_1RC1LC_0RD1RA_---1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1393_02 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA1RE_1RE0RB_1LF1RG_1RC0LF_0RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1393_03 : ~halts (TM_from_str "1RB0RB_1RC0LE_1RD0RA_0RE1LC_0LF1LC_1LG---_0LB1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1393_04 : ~halts (TM_from_str "1RB0RE_0RC0RB_1LD1RD_1LE1LA_1LG1LF_0LD---_0RD0LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
