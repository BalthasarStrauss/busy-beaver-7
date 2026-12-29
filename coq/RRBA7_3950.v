(* RRBA7_3950.v — 5 machine-checked BB(7) RRBA proofs (shard 3950) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3950_00 : ~halts (TM_from_str "1RB1RG_0LC0LF_1RE1LD_1LB0RF_1RF0RE_0RA0LD_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3950_01 : ~halts (TM_from_str "1RB---_0LC0RE_1LD1LC_1LA0LG_1RB1RF_1RB0RG_1LB1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3950_02 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RD_0RE0RG_1LF0LA_1LB0LD_1LE1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3950_03 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1LA_1LE0LF_1LF1RE_0LG0RC_1RE1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3950_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LC_0RE1LG_1LD1RB_1RE1RB_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
