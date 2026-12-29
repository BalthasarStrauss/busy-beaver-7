(* RRBA7_4126.v — 5 machine-checked BB(7) RRBA proofs (shard 4126) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4126_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LC0RD_0RB1RE_0LA1LF_0LD0LA_1LE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4126_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LE0LD_1LE0LC_0LF1LG_1RA0RF_---1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4126_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_1RE1RB_0LF1LD_---1RA_0LC1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4126_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LF0LD_0RE0RA_0LC0RE_1LA1RB_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4126_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD1LB_1LA1LC_1RF0RE_1RD0RF_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
