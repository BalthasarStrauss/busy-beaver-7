(* RRBA7_4113.v — 5 machine-checked BB(7) RRBA proofs (shard 4113) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4113_00 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LD1LF_1LA1LE_0LA0LC_0RB0LG_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4113_01 : ~halts (TM_from_str "1RB1RD_1RC1RB_0LD0RF_1LE1LE_1LA0LD_0RB0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4113_02 : ~halts (TM_from_str "1RB1RD_1RC1RB_0LD0RF_1LE1LE_1LA0LD_0RB1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4113_03 : ~halts (TM_from_str "1RB1RD_1RC1RB_0LD0RF_1RD1LE_1LA0LD_0RB0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4113_04 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LD0LC_1RA1LF_1LA0RA_0LE0LB_---0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
