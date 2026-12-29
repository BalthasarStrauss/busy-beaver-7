(* RRBA7_4058.v — 5 machine-checked BB(7) RRBA proofs (shard 4058) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4058_00 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LB0LD_1LE0LB_1RF1LC_1RA0RF_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4058_01 : ~halts (TM_from_str "1RB0RG_1LC0LD_0LF0LD_0RE0RF_0LB---_1RA1RE_1LC1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4058_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_1LE---_1RB0LC_0LE1RE_1LG0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4058_03 : ~halts (TM_from_str "1RB0RG_1LC0RC_1RE0LD_1LC1LB_---0RF_1RA1RF_0RB1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4058_04 : ~halts (TM_from_str "1RB0RG_1RC0LD_0LB---_1RG1LE_0RE1LF_0LD0LD_1RA0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
