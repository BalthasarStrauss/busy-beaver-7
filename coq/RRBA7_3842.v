(* RRBA7_3842.v — 5 machine-checked BB(7) RRBA proofs (shard 3842) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3842_00 : ~halts (TM_from_str "1RB0RA_1RC0RC_1RD0RG_1LE0LF_1RA0LF_1LD1LD_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3842_01 : ~halts (TM_from_str "1RB0RD_1RC---_1RD0RG_1LE1RA_1LC1LF_0RD1RG_0LG0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3842_02 : ~halts (TM_from_str "1RB1LB_1RC0LA_0LD1RE_0RF0RE_1LC1RD_1LA0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3842_03 : ~halts (TM_from_str "1RB1LB_1RC0LB_1RD0RD_0LA1LE_1LB0RF_1RD1RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3842_04 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1RB_0LE0LE_1RF0LC_0RG---_0RA0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
