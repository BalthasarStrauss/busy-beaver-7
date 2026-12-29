(* RRBA7_3943.v — 5 machine-checked BB(7) RRBA proofs (shard 3943) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3943_00 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_0LE0LB_1LA0LB_0RC0RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3943_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LF1LD_0LE0RF_1LA1RE_0LE1LG_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3943_02 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LE0RB_1RC0RB_0LF1LC_1LA0LG_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3943_03 : ~halts (TM_from_str "1RB0RF_1LC1LF_0RA0LD_1LE---_1RF0LE_0LG0RA_1LE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3943_04 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RA1LD_1LE0LC_1LB---_1RC0RF_0RF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
