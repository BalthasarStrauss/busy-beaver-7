(* RRBA7_3980.v — 5 machine-checked BB(7) RRBA proofs (shard 3980) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3980_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0LD_1LE1LA_1LF1LC_0RD1LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3980_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA---_1RA0RF_1LA0LG_1LF1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3980_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RE_1LA0LG_0RD0LF_0RE1RE_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3980_03 : ~halts (TM_from_str "1RB1LF_1RC0RB_0LD1RA_1LA0LE_1LC1LF_1LG1LD_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3980_04 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1RG_1LA0LD_1RC---_0LB0LC_0RC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
