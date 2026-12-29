(* RRBA7_3872.v — 5 machine-checked BB(7) RRBA proofs (shard 3872) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3872_00 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD1RC_0LE0LA_0RF1LF_1RG1LD_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3872_01 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RD1LC_1RA0LE_0RD1LE_1RG0LD_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3872_02 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RD1RA_1LE0RC_1LF0LD_1LG0LD_1RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3872_03 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RD1LC_0RB1LE_0LC0RD_0RA0RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3872_04 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA1RG_---1LE_0LF1RA_1LA0LG_0RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
