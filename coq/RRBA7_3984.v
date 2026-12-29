(* RRBA7_3984.v — 5 machine-checked BB(7) RRBA proofs (shard 3984) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3984_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0RA_0LE---_1RD1LF_0LA1LA_1LG0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3984_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0RA_0LE---_1RE1LF_0LA1LA_1LG0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3984_02 : ~halts (TM_from_str "1RB---_0LC0LB_1RD0LD_0RE0LB_1LB1RF_0RG1RA_1RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3984_03 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LF_1RF0LB_1RA1LG_0RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3984_04 : ~halts (TM_from_str "1RB---_1LC1LB_0RG0LD_0LE1RC_1RF0LB_1RF0RA_0LF1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
