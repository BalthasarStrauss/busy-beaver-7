(* RRBA7_3996.v — 5 machine-checked BB(7) RRBA proofs (shard 3996) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3996_00 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RG1LD_1LE0LC_1LF---_1LC1RA_1RC0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3996_01 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RB_0LF0RE_1LA0RC_0LD1RE_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3996_02 : ~halts (TM_from_str "1RB1RA_0LC0RF_1RE1LD_1LE0LE_0LB0LE_0RG---_1RA1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3996_03 : ~halts (TM_from_str "1RB1RA_0RC0RA_1RD0RF_1LE1LG_0LA0LD_1RE---_0RE1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3996_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD0LC_1LE0RF_1RB0LG_0RB0RE_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
