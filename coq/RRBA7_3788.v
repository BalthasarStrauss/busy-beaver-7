(* RRBA7_3788.v — 5 machine-checked BB(7) RRBA proofs (shard 3788) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3788_00 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LB0RF_1LE0LD_1LF1RA_1LG---_1RE1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3788_01 : ~halts (TM_from_str "1RB0RF_0LC1LG_1LD1LC_0RE0LB_0RB1LF_1RE1RA_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3788_02 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LA_1RA1LE_0LA1LF_0LC1RD_0RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3788_03 : ~halts (TM_from_str "1RB1LA_1LC1LD_1RD0LB_0RF1RE_0RA0RC_1LB1RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3788_04 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LB0RF_1RF1LE_0LA0LD_0RE0RG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
