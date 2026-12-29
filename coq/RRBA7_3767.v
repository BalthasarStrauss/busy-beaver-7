(* RRBA7_3767.v — 5 machine-checked BB(7) RRBA proofs (shard 3767) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3767_00 : ~halts (TM_from_str "1RB0RC_0LC1LA_0LE1LD_1RA0LF_0RD1LE_0LG---_1LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3767_01 : ~halts (TM_from_str "1RB0RC_0RC---_1LB1RD_0RE1RE_1LF0LA_1LG0LD_0LB0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3767_02 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0RE0LF_1LF1RA_0LA1LG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3767_03 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LC_1RE0LC_0LA---_1RG0RB_1LC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3767_04 : ~halts (TM_from_str "1RB1LB_1LC0RB_0LE1LD_1LA0LF_0RA1LF_0LG---_0LE0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
