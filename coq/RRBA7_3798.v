(* RRBA7_3798.v — 5 machine-checked BB(7) RRBA proofs (shard 3798) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3798_00 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LB1RA_0LE0LD_0RG0LF_1LE0LG_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3798_01 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LD_1RE0LD_0LF---_1RA1LF_0RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3798_02 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_1LE0LB_1RB1LG_0RA1LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3798_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1LG_0LA1RB_0RF0RA_1LG---_1LD0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3798_04 : ~halts (TM_from_str "1RB0LD_0LC0RD_1LE0RD_0RE0RB_1LF0LB_1LA1LG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
