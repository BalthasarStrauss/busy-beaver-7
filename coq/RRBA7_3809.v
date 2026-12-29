(* RRBA7_3809.v — 5 machine-checked BB(7) RRBA proofs (shard 3809) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3809_00 : ~halts (TM_from_str "1RB1RA_0LC0RF_0RD1LC_1LD0LE_1LA---_0RG1LB_0LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3809_01 : ~halts (TM_from_str "1RB1RA_0LC1RF_0LF1LD_1RA0LE_1LC0RB_0RA1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3809_02 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RD0LB_0RC1RE_1RF0RG_1RB0RF_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3809_03 : ~halts (TM_from_str "1RB1RG_0LC---_1LF0LD_1RE1LC_0RC0RB_1RA1RD_1LF0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3809_04 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RA_1LB0LC_1LF0RB_1LG0RB_0LD1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
