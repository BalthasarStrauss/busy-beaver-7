(* RRBA7_2222.v — 5 machine-checked BB(7) RRBA proofs (shard 2222) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2222_00 : ~halts (TM_from_str "1RB1RF_1LC1RG_0RF0LD_0LE0RC_1LF0LA_0RA0LD_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2222_01 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RC_1LE0LG_0RB0LF_1LA---_1LA1LD") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2222_02 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LA1RC_1LE1LD_1LB1RD_---1RG_0RA0RG") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2222_03 : ~halts (TM_from_str "1RB0LF_1RC1RF_0RD1RE_1LE0RC_1LA1RA_0RG0LA_1RC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2222_04 : ~halts (TM_from_str "1RB0LG_1LC1LF_1RD1LB_0RE0RD_1LE0LC_0LA1RE_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
