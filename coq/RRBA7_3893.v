(* RRBA7_3893.v — 5 machine-checked BB(7) RRBA proofs (shard 3893) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3893_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0LE_0RF1RF_0RB0RB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3893_01 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0LG_0RF---_0RB0RB_1RD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3893_02 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LB_0RF---_0RB0LE_1RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3893_03 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LC_0RF0RB_1LE0RB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3893_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LC1LA_0RB1RE_0RD0RF_0RG0LE_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
