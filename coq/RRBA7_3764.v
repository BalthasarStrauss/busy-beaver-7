(* RRBA7_3764.v — 5 machine-checked BB(7) RRBA proofs (shard 3764) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3764_00 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_0LF1RE_1LD1LA_0RB1RG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3764_01 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RF0RD_0RE---_1LF0RA_1LB0LD_1RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3764_02 : ~halts (TM_from_str "1RB0RB_1LB0LC_1LD1RE_1RB0LD_0RF---_0RA0RG_1RC1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3764_03 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LF_1LE1RA_0RC0LC_0LG1RE_1RG0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3764_04 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LB_1RA1LG_0RF1LE_0LD1RA_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
