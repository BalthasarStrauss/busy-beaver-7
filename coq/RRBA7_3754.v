(* RRBA7_3754.v — 5 machine-checked BB(7) RRBA proofs (shard 3754) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3754_00 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LD0RB_1RE---_1LF0RE_1LG1LB_0LF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3754_01 : ~halts (TM_from_str "1RB1LD_1LC---_1RD0LC_1RE1RG_0RD1RF_1LA1RF_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3754_02 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD0LB_0LE---_1RA1LE_1LG0RA_1LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3754_03 : ~halts (TM_from_str "1RB1RG_1RC0LF_0LD0RA_1LF1LE_1LE0LD_1RC1RA_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3754_04 : ~halts (TM_from_str "1RB0LB_1RC0LB_1LD---_1RE0LD_1RF1RG_0RE0RA_1LB1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
