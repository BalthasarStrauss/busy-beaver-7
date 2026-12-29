(* RRBA7_4045.v — 5 machine-checked BB(7) RRBA proofs (shard 4045) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4045_00 : ~halts (TM_from_str "1RB1RF_1RC1RB_1RD0RG_0LE---_1LA0LF_1LE1LE_0RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4045_01 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_0LE1LB_0RF0LF_1RC0LB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4045_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RD0LC_1RE---_1LF1RA_1RA1LF_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4045_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0LE_1RB0LC_1LF1RE_1RE1LD_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4045_04 : ~halts (TM_from_str "1RB1RG_1RC0RC_0LC0RD_1LE0LC_1LF1RD_1RA0LD_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
