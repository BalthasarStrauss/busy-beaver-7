(* RRBA7_840.v — 5 machine-checked BB(7) RRBA proofs (shard 840) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_840_00 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD0RD_1LE0RC_0LB1LF_0LB---_0LF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_840_01 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LG0LD_1LE0RC_1LF0LG_1LA1LE_0LD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_840_02 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RD0LC_1LA---_1RA0RF_0RD1RG_1RE0RF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_840_03 : ~halts (TM_from_str "1RB1LB_1RC1LG_1LD0RA_1LE0LD_1LB1LF_---1LG_0LD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_840_04 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD---_1RA1LE_1RB0LF_1LG0RA_1LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
