(* RRBA7_4186.v — 5 machine-checked BB(7) RRBA proofs (shard 4186) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4186_00 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_1LE0LG_1RC1LD_1RB0LG_0LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4186_01 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD0LE_0RE0RA_1LF1LB_1RA0LC_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4186_02 : ~halts (TM_from_str "1RB0RF_0RC1LF_1LD---_0RD0LE_1LF1LD_1RA1LG_1RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4186_03 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LB_1RE0LB_1RA0RE_0RC0RC_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4186_04 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD0LD_1LC1LE_---1LF_0LG0LC_1RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
