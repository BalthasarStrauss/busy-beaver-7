(* RRBA7_4078.v — 5 machine-checked BB(7) RRBA proofs (shard 4078) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4078_00 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0RF_1RA0LE_0LD0LC_0RG---_1LF1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4078_01 : ~halts (TM_from_str "1RB0RA_1RC0RD_0LB1RF_1LE0RD_1LF---_1RA0LG_0LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4078_02 : ~halts (TM_from_str "1RB0RC_1LA1RG_1RG1LD_1LE0LC_1LF---_1LB0LC_0RD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4078_03 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD1RE_1LE1RF_0LB0LC_0RA1RG_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4078_04 : ~halts (TM_from_str "1RB0RD_1LB1LC_1RD1RA_1LE0RC_1LF0LD_1LG0LD_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
