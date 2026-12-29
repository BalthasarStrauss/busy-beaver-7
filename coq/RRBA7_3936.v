(* RRBA7_3936.v — 5 machine-checked BB(7) RRBA proofs (shard 3936) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3936_00 : ~halts (TM_from_str "1RB---_1LC1LD_1LE1LA_1RE0LB_1LD0RF_0LG1RF_1LG0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3936_01 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LC_0RE1RA_0LB1RF_0RG1RC_1LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3936_02 : ~halts (TM_from_str "1RB---_1LC1RB_1RA1LD_1LE0LC_1LF0RG_1RE0LA_1RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3936_03 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LC_1RE0LF_1RB1RF_0LG0LE_0LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3936_04 : ~halts (TM_from_str "1RB---_1LC1RF_1RD1LB_1RA0RE_0RG0RB_0RE0LC_0LG1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
