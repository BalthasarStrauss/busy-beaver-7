(* RRBA7_4008.v — 5 machine-checked BB(7) RRBA proofs (shard 4008) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4008_00 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RC_1RE1RA_1RF0RG_1LB1LA_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4008_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_1LA1RB_0RA1LF_0LA1LF_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4008_02 : ~halts (TM_from_str "1RB0RA_0RC0RG_0RD0LA_0LE1RA_1LF1LE_0LB1LB_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4008_03 : ~halts (TM_from_str "1RB0RA_0RC0RG_1LD---_0RE0LC_1LF1LE_1RA1LG_0RD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4008_04 : ~halts (TM_from_str "1RB0RC_0LA0LG_1RD0RC_1LE0RA_1LB1LF_0RG---_1RD0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
