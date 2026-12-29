(* RRBA7_3685.v — 5 machine-checked BB(7) RRBA proofs (shard 3685) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3685_00 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0RB_0LE0RA_1RF---_1LA1LD_1LB0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3685_01 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LB0RF_0LA0LE_1RF1LD_0RD0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3685_02 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LF1LA_0RG0RE_0LB1RF_0RD0LE_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3685_03 : ~halts (TM_from_str "1RB1LD_0LC1LF_1RA0RD_1RE---_1LF0RA_1LD0LG_0LB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3685_04 : ~halts (TM_from_str "1RB1LD_1LC0RF_1RD1RC_1LA1RE_0RC0LE_---1RG_0LE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
