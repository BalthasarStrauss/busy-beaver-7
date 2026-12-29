(* RRBA7_3981.v — 5 machine-checked BB(7) RRBA proofs (shard 3981) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3981_00 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1RE_1LE---_1LF0LE_0LA1RB_1RF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3981_01 : ~halts (TM_from_str "1RB1LG_1LC1RC_1RD0LC_0RE1RA_0LB1RF_0RG---_1LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3981_02 : ~halts (TM_from_str "1RB1LG_1LC1RF_0RA0LD_1LE1LA_0RF0RA_0RC0LB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3981_03 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0RA_1LE1LC_1LF0LD_1RC0LG_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3981_04 : ~halts (TM_from_str "1RB1RB_1LC0LF_1RE0LD_0LC0LB_1RA0RE_0RB1RG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
