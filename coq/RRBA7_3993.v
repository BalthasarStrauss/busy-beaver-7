(* RRBA7_3993.v — 5 machine-checked BB(7) RRBA proofs (shard 3993) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3993_00 : ~halts (TM_from_str "1RB0RG_0RC1LE_0LD0LA_1RE0LF_1RF0RA_1LD1RC_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3993_01 : ~halts (TM_from_str "1RB1LA_1LC1LD_1RD0LB_0RF1RE_0RA0RC_0LA0RG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3993_02 : ~halts (TM_from_str "1RB1LA_1RC1RG_1LD0RE_1RE0LD_1RF---_1LA1RB_0LD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3993_03 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LE1LD_1LA1LG_0RA1LF_1RD---_0LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3993_04 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LE1LD_1RC1LA_0RA1LF_0LG---_0LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
