(* RRBA7_3649.v — 5 machine-checked BB(7) RRBA proofs (shard 3649) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3649_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD1RB_0LA1RE_1LA1LE_---1RG_0RB0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3649_01 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RD1RA_1LE0RC_1LF0LD_1LG0LD_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3649_02 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LE1LD_1RC1LA_0RA1LF_0LG---_0LE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3649_03 : ~halts (TM_from_str "1RB0LF_1RC1LE_0RD1RD_1RE1RD_1LF0RC_---1LG_1LA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3649_04 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD0RF_1LB1LB_---0LD_1LC1RG_0LE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
