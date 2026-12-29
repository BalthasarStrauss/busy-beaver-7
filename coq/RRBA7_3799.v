(* RRBA7_3799.v — 5 machine-checked BB(7) RRBA proofs (shard 3799) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3799_00 : ~halts (TM_from_str "1RB0RE_0LC0RA_1LA0LD_1LC1LE_1LF0RB_0LG1LG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3799_01 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RB0LD_1LA0LF_1RA0RE_1LD0LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3799_02 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LE1LD_1LA0LG_0RA1LF_1RC---_0RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3799_03 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD0RA_0LE1LG_1LB1LE_0LC1LD_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3799_04 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD0RA_0LE---_1LE0LF_1RF1LG_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
