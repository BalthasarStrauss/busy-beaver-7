(* RRBA7_4016.v — 5 machine-checked BB(7) RRBA proofs (shard 4016) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4016_00 : ~halts (TM_from_str "1RB1LE_0RC0LD_1LD0RF_0LA1RG_0LB1LD_0LA1LF_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4016_01 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_1LA0LB_0RA1LF_0LG---_1RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4016_02 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RC0LD_1LA1LG_1RB1RA_1LC0LB_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4016_03 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LC1RD_0RB1LE_---1LA_0LA0LG_1LD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4016_04 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RF_0LE0RB_1LF0RD_0LB0LA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
