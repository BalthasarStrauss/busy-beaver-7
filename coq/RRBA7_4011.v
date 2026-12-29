(* RRBA7_4011.v — 5 machine-checked BB(7) RRBA proofs (shard 4011) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4011_00 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LD0LE_0LG1RA_1RF0RG_1LB---_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4011_01 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_1RE0LB_0RB1LF_1RE1RA_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4011_02 : ~halts (TM_from_str "1RB0RF_0RC0RG_0LD---_1LD0LE_1LF1LF_0LG1LG_1RA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4011_03 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RF0LD_0LE1LA_0RC1LG_1LD0RF_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4011_04 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RE1LD_0LE0LG_0RA---_1LG1RA_0LA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
