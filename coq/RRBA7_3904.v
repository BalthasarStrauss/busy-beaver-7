(* RRBA7_3904.v — 5 machine-checked BB(7) RRBA proofs (shard 3904) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3904_00 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LD1LC_0RA1LB_1RC0RF_1RA0RB_1RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3904_01 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA0LE_1LA0RF_1RF1LC_0RC0RG_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3904_02 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RC0LD_1LE0LG_1RB1LF_1LC0LB_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3904_03 : ~halts (TM_from_str "1RB1RE_1LC1LA_1LD0LB_0RA1RF_0RB0RD_0LC0RG_---0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3904_04 : ~halts (TM_from_str "1RB1RG_0LC---_1LD0LC_1RE1LD_0RA1LF_0LD0RE_0RF0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
