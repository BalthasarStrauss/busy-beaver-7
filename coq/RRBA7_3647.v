(* RRBA7_3647.v — 5 machine-checked BB(7) RRBA proofs (shard 3647) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3647_00 : ~halts (TM_from_str "1RB0LF_1LC1LD_0RA1LA_1LF1RE_1RB0RD_0LE0LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3647_01 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RE1LD_1LC0LF_---1RD_1RB1LA_1RF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3647_02 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LA0LD_1RE1LC_0RC1RG_0LD0RE_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3647_03 : ~halts (TM_from_str "1RB0LG_0LC---_1RG1LD_1RE0LA_1RA0RF_1RE1RB_1LC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3647_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RA1LD_1LE1LD_0RF0LG_1LE0RG_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
