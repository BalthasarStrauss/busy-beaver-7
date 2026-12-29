(* RRBA7_3819.v — 5 machine-checked BB(7) RRBA proofs (shard 3819) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3819_00 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD1LD_1LA1LC_1RF1RB_1LC1LB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3819_01 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LB1RD_0RF1LE_1RF0LE_0RC0RG_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3819_02 : ~halts (TM_from_str "1RB0RB_1RC0LD_1RD0RF_1LE1LF_0RE1LA_0LG1LB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3819_03 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD1RA_1RE0LD_1LB0RG_0RE0LC_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3819_04 : ~halts (TM_from_str "1RB0RC_0LC0RD_0LE1LD_1RA0LF_0RD1LE_1LG---_1LA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
