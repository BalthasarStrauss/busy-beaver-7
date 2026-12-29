(* RRBA7_3969.v — 5 machine-checked BB(7) RRBA proofs (shard 3969) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3969_00 : ~halts (TM_from_str "1RB0LA_0RC1LG_0LD1RE_1LA1RA_0RF---_1LG0RB_1RD1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3969_01 : ~halts (TM_from_str "1RB0LA_0RC1RE_1LD0RB_0LD1RE_1LA0RF_0RG0LD_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3969_02 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD0LA_1RD1RG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3969_03 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LB_0RF---_1LG0RB_1RD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3969_04 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA1LG_0RF---_0RB0RB_1RD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
