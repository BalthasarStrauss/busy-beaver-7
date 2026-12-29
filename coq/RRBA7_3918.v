(* RRBA7_3918.v — 5 machine-checked BB(7) RRBA proofs (shard 3918) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3918_00 : ~halts (TM_from_str "1RB1RA_0LC0LG_0RD1LC_0RE1RE_1RF0RA_1RG---_1LB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3918_01 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RD0LC_1LE0RF_1RG1LB_1LA0RD_---1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3918_02 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RD1LB_1LA0RE_---1RF_1LC0RD_0RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3918_03 : ~halts (TM_from_str "1RB1RA_1RC0LC_1LD0RF_1LB0RE_---1RD_0RB1RG_0RF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3918_04 : ~halts (TM_from_str "1RB1RC_0RC1LE_1RD1LG_1LB0RD_1LF---_1LC1RA_0LB0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
