(* RRBA7_3902.v — 5 machine-checked BB(7) RRBA proofs (shard 3902) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3902_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RF_1RE0LG_0LA1LF_0RD0RA_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3902_01 : ~halts (TM_from_str "1RB1LE_1RC1RG_1RD---_1LE1RB_1LF0LE_1LA0RG_0LE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3902_02 : ~halts (TM_from_str "1RB1LF_0RC1LE_1RD0LA_1LB0RG_1LF---_1LD0LA_1LD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3902_03 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RB0LD_0RD1LE_1LF0LC_1LB---_0LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3902_04 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LE_1LC1RA_1LG0LF_0RC0LF_1RG0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
