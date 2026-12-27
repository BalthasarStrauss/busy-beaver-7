(* RRBA7_3344.v — 5 machine-checked BB(7) RRBA proofs (shard 3344) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_3344_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_1RD0LD_1LE0RA_0LB0LF_0LG---_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3344_01 : ~halts (TM_from_str "1RB1RF_0LC0RD_0LE1LA_0RC---_1RA0LF_1LG1LE_0LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3344_02 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD0RA_---1LE_1RC0LB_0RA1RC_0LD0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3344_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_0RE0LB_1RF1RE_0LD0RD_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3344_04 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0LE_1RA1RE_1LC1LF_1RB0RD_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
