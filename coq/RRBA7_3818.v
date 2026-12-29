(* RRBA7_3818.v — 5 machine-checked BB(7) RRBA proofs (shard 3818) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3818_00 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD1RF_1RA1LD_0RA1LE_0RG0LA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3818_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD1RE_1LB0LG_1LC0RF_1LG0RB_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3818_02 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RC_1LE1LD_1RE0LF_---0LG_1RA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3818_03 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA0RD_1RE---_1RC1RE_1LE0LG_0RB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3818_04 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0LC_1LE1RA_0RB1RF_0LD1LF_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
