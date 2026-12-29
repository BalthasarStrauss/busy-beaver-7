(* RRBA7_4147.v — 5 machine-checked BB(7) RRBA proofs (shard 4147) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4147_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LF_0RD1LB_1RA1LE_0RD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4147_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0RE1RE_0LF1RC_0LB1LB_0RD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4147_02 : ~halts (TM_from_str "1RB---_1LC1RB_1RE0LD_1LE1RC_1LF0LG_1LA0RB_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4147_03 : ~halts (TM_from_str "1RB---_1RC0LF_0RD1RG_0LE0RB_1LB1RG_1LG0LF_0LD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4147_04 : ~halts (TM_from_str "1RB---_1RC1LD_1RD0LE_1LE1RG_0LG0LF_1RE0LF_1RA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
