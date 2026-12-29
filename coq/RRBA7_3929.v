(* RRBA7_3929.v — 5 machine-checked BB(7) RRBA proofs (shard 3929) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3929_00 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LA1LD_0LE0LG_0RA---_1LG1RA_0LA0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3929_01 : ~halts (TM_from_str "1RB0RG_1LC0RG_0RD1LB_1LF0LE_1RD---_1RG0LD_1LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3929_02 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0RA_0LE---_1LF0RD_0LA1LA_1LD0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3929_03 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD1LF_0LE1RE_0RA0LC_1LD1RE_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3929_04 : ~halts (TM_from_str "1RB0RG_1RC1LD_0LB---_1LE0LB_1RF1LG_1RA0RF_1RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
