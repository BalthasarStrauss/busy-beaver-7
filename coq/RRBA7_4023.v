(* RRBA7_4023.v — 5 machine-checked BB(7) RRBA proofs (shard 4023) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4023_00 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RB_0LD1LE_1RF0LG_1RB1RE_1LF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4023_01 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RF_1LE1RB_1LB1LE_0RD0LD_0RF0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4023_02 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0LE_0LE1RA_0LG1RF_1LE0RB_0RA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4023_03 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RF_0LE0LD_1RA1LB_1RC1RD_0LE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4023_04 : ~halts (TM_from_str "1RB---_1LC0RF_0RC0LD_1LE1LA_0RD1LG_1RB1RE_1LC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
