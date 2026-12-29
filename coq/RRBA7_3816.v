(* RRBA7_3816.v — 5 machine-checked BB(7) RRBA proofs (shard 3816) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3816_00 : ~halts (TM_from_str "1RB0LA_1RC0LA_1LD---_1RE0LD_1RF1RA_0RE1LG_1LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3816_01 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LA0LD_1RE1LC_0RC1RG_0LD0RE_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3816_02 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE1LE_0RF0RF_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3816_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LB0LA_0LF1RE_0LD0RA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3816_04 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LD0LC_1RE1LA_1RG0RF_1RB---_1RB0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
