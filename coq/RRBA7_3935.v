(* RRBA7_3935.v — 5 machine-checked BB(7) RRBA proofs (shard 3935) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3935_00 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RD0LC_0RE1RA_0LB1RF_0RG---_0RD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3935_01 : ~halts (TM_from_str "1RB---_0LC0LA_1RD1LB_0RD1RE_1LF0RG_1LB1LE_1RF0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3935_02 : ~halts (TM_from_str "1RB---_1LC0LE_1RF0LD_1RA1LB_0RE1LB_1RG1RF_1RD0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3935_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LC_0RE1LG_0RG1RB_1RE0RG_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3935_04 : ~halts (TM_from_str "1RB---_1LC1LB_0RF0LD_0LE1RE_0RF0LB_0LG1RF_1RG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
