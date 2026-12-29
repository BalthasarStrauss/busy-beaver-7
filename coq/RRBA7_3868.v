(* RRBA7_3868.v — 5 machine-checked BB(7) RRBA proofs (shard 3868) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3868_00 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RG_1LB0LE_0LE0LF_0RC1RE_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3868_01 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1LB0LE_0RC1RF_0LF0LE_1RA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3868_02 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LD0RE_1LA0RF_0RC1RD_0RG0LD_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3868_03 : ~halts (TM_from_str "1RB0LA_0RC1LD_1LD0RE_1LA0RF_0RC1RD_1RG0LD_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3868_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD0RB_0LD1RE_0LB---_1LA0RG_0RE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
