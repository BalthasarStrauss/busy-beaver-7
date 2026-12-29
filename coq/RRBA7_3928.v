(* RRBA7_3928.v — 5 machine-checked BB(7) RRBA proofs (shard 3928) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3928_00 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LC_1LA0LF_1RB1RA_1LB0LG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3928_01 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LC_1LA0LF_1RB1RA_1LB1LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3928_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_1LD1LC_1LE0LG_1RB1RA_1LB---_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3928_03 : ~halts (TM_from_str "1RB0RF_1LC---_0RE1LD_1RE0LG_0LF0RF_1LG0RC_0LA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3928_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LD_0LE1RD_1LA0LB_0RC0RG_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
