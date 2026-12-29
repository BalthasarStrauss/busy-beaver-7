(* RRBA7_4128.v — 5 machine-checked BB(7) RRBA proofs (shard 4128) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4128_00 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD0RE_1LE---_1RA0LF_0LB0LC_0LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4128_01 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD1LA_1RD0LE_1LF1RE_1RA0LD_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4128_02 : ~halts (TM_from_str "1RB0RA_0RC1RF_1LD0LC_1LE0RG_1RA0LE_---1RG_1RE1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4128_03 : ~halts (TM_from_str "1RB0RA_1LC0RG_1RF0LD_1LE---_0LB0LG_0LA0RB_0LC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4128_04 : ~halts (TM_from_str "1RB0RA_1RC0RD_0LB1RF_1LE0RG_1LF---_1RA0LG_0LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
