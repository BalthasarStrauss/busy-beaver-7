(* RRBA7_3896.v — 5 machine-checked BB(7) RRBA proofs (shard 3896) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3896_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RB_1RC0RB_0RF1LC_1LA1LG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3896_01 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1LA_1LE0LF_0LF0LE_1LA1RF_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3896_02 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LD1LD_1LA0LA_1RF1LE_0RB0RF_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3896_03 : ~halts (TM_from_str "1RB0LG_1RC1RB_0RD0RF_0LE---_0LF1RG_0RB1RD_1LE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3896_04 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1LB_1LE0LD_1LF0RA_1RA1LC_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
