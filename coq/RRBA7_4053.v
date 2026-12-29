(* RRBA7_4053.v — 5 machine-checked BB(7) RRBA proofs (shard 4053) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4053_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD0LC_0LE1LF_1RA0RG_---1LB_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4053_01 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD1RB_1RE0RG_1LA0RD_1LB0LA_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4053_02 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD1RG_0RE0LF_1LF0RF_0LA1RD_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4053_03 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LD0LC_0LE1LF_1RA0RG_---1LB_1RA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4053_04 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RA1LD_1RE1LA_0RD0LF_0LC1LE_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
