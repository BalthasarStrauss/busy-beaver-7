(* RRBA7_3831.v — 5 machine-checked BB(7) RRBA proofs (shard 3831) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3831_00 : ~halts (TM_from_str "1RB1RG_0RC0RB_0LD1RF_1LE1RE_1RD0LA_0RB0RA_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3831_01 : ~halts (TM_from_str "1RB1LA_1RC1RG_1LD1RC_1RE0LE_1RF0LE_0LA---_0RD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3831_02 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LE1LD_1LA0LG_0RA1LF_0LG---_0RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3831_03 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE0RD_0LB1RF_1RG---_1RC1LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3831_04 : ~halts (TM_from_str "1RB0LG_1LC---_1RD0LC_1RE1RG_0RD1LF_1LA1RF_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
