(* RRBA7_3948.v — 5 machine-checked BB(7) RRBA proofs (shard 3948) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3948_00 : ~halts (TM_from_str "1RB1RD_1LC---_1LE1RD_0RF0RC_1LF0RG_0RA0RG_0RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3948_01 : ~halts (TM_from_str "1RB1RD_1LC0LE_0LF1LD_0RB0RF_1LF---_1RG1LC_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3948_02 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA---_1RG1LE_1LA0LD_1LA0RG_0RE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3948_03 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD0LB_1RE1RG_0LE0RA_1LC0RD_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3948_04 : ~halts (TM_from_str "1RB1RF_0LC1LA_1RE1LD_1LB0LD_0RD---_1RC0RG_1RF0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
