(* RRBA7_3703.v — 5 machine-checked BB(7) RRBA proofs (shard 3703) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3703_00 : ~halts (TM_from_str "1RB1LA_1LC0RF_1RE0LD_1LC1LG_0RB0RA_1RG---_0RC0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3703_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD---_1LE0LG_1RF1LB_1LC0RG_0RF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3703_02 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA1RG_0LB1LF_0LA1LD_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3703_03 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RA0LD_0LE1LA_1LC0RE_0LC---_0RC0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3703_04 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD0LA_1RD0RG_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
