(* RRBA7_3851.v — 5 machine-checked BB(7) RRBA proofs (shard 3851) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3851_00 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD0RB_0RE---_1RF0RB_1LG0LG_0LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3851_01 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LC1RF_1LC1LD_1RG0RA_1RE1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3851_02 : ~halts (TM_from_str "1RB---_0RC1LE_1RD0RF_1LB0RF_1LD0LG_1LG1RC_0LC0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3851_03 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RE1RA_0LB1RF_0RG1RG_0RD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3851_04 : ~halts (TM_from_str "1RB---_1LC1LE_1LD1LC_1LA0LB_1RE0RF_1RG1RG_0RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
