(* RRBA7_4160.v — 5 machine-checked BB(7) RRBA proofs (shard 4160) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4160_00 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LD1LC_1LE0LG_0RA---_1LF1RA_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4160_01 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1RB0LE_0LA1LG_1RA---_0LC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4160_02 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LF0LD_0RE1LD_1LC0LG_1RB0LF_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4160_03 : ~halts (TM_from_str "1RB0RG_0RC0RF_0LD0LC_1LE1RD_---0LF_1LG1LB_1RA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4160_04 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LB0LD_1LE0LB_1RD0LC_1LG1RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
