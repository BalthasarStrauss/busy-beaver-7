(* RRBA7_4205.v — 5 machine-checked BB(7) RRBA proofs (shard 4205) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4205_00 : ~halts (TM_from_str "1RB0LB_0RC0LE_1RD0RF_1LB0RD_0LA0RA_0LE1RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4205_01 : ~halts (TM_from_str "1RB0LB_0RC0LG_0LD0LE_0RE---_1RF0RC_1LB0RG_0LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4205_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0RD_1RE1LA_0RG0RF_0RD1RG_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4205_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1RD_0LA0LE_1RF---_0RD0LG_0RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4205_04 : ~halts (TM_from_str "1RB0LC_1RC0RG_0LD0LE_0RE0RE_1LF0RC_1LA---_1RD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
