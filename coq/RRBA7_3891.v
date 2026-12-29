(* RRBA7_3891.v — 5 machine-checked BB(7) RRBA proofs (shard 3891) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3891_00 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RB_0LD1LE_1RA0LF_1LG0LE_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3891_01 : ~halts (TM_from_str "1RB1RF_0LC1RC_1LA0RD_0RE0RG_1LA0LF_1RD1LE_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3891_02 : ~halts (TM_from_str "1RB1RF_1LC1LB_0RE1LD_1LE0RB_1RF0LG_1LF0RA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3891_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RD0LC_0RE1RA_0LB1RF_0RB1LG_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3891_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1RE1LA_1RF0RA_1RB0RE_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
