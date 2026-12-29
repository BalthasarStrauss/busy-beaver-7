(* RRBA7_3875.v — 5 machine-checked BB(7) RRBA proofs (shard 3875) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3875_00 : ~halts (TM_from_str "1RB0RG_1LC1LG_0RD0LB_1RF1LE_0LD---_0RF1RG_1LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3875_01 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1RF_1RE0RD_1LC0RA_---1LG_1LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3875_02 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0RA_0LE---_1RD1LF_0LA1LA_1LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3875_03 : ~halts (TM_from_str "1RB0RG_1RC1RB_1LD0RA_1RA0LE_1LB0LF_1LD1RF_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3875_04 : ~halts (TM_from_str "1RB1LC_0RC1LD_0LD0LA_1RE1LF_1RF1RG_0LE0RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
