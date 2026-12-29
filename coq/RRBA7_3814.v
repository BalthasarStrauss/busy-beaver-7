(* RRBA7_3814.v — 5 machine-checked BB(7) RRBA proofs (shard 3814) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3814_00 : ~halts (TM_from_str "1RB1RC_1RC1RF_1RD1LE_0RE0RG_1LA0LC_1LA0RD_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3814_01 : ~halts (TM_from_str "1RB1RD_1LC---_1LE1RD_0RF0RC_1LF1LD_0RA0RG_0RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3814_02 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LB1RA_1RE0LB_0RF0RE_0LC1RG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3814_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_1RD0RF_0LE0RB_0LB1LF_0LB0LA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3814_04 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RA_1LA---_1LE0LF_1LE1LG_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
