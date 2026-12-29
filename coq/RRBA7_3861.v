(* RRBA7_3861.v — 5 machine-checked BB(7) RRBA proofs (shard 3861) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3861_00 : ~halts (TM_from_str "1RB0RG_1RC0RE_0LD0RF_1RA1LE_0LA0LD_0RE1LD_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3861_01 : ~halts (TM_from_str "1RB0RG_1RC1RB_0LD0RF_1RA1LE_0LA0LD_1RB1LD_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3861_02 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1RF_1LA0RB_0LA0RB_0RD0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3861_03 : ~halts (TM_from_str "1RB1LB_0LC0RE_1LA1LD_0LC1LG_1RA1RF_1LD0RE_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3861_04 : ~halts (TM_from_str "1RB1LB_1RC0LA_0LD1RE_0RF0RE_1LC1RD_1LA0RG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
