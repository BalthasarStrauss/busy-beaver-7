(* RRBA7_4169.v — 5 machine-checked BB(7) RRBA proofs (shard 4169) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4169_00 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RF0LD_1LE---_0LB1LG_0LB1LA_0LC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4169_01 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD0LC_0RA1LC_0RF1RA_0RB1RG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4169_02 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD0LC_0RA1LC_1RF1RA_1LB1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4169_03 : ~halts (TM_from_str "1RB1RE_1RC0RG_0LD0LA_1LA1LC_1LF1RB_---1LD_0RA0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4169_04 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA1LD_1LC---_0RA0RC_1RA1LG_0LE0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
