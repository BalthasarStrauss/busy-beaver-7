(* RRBA7_3650.v — 5 machine-checked BB(7) RRBA proofs (shard 3650) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3650_00 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0LE_0RF1RF_1LE0RB_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3650_01 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LG_1LA0LF_1RG---_1LC0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3650_02 : ~halts (TM_from_str "1RB0LC_1RC1RG_1RD0LF_0LE---_1RF1LA_1LE1RF_0LG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3650_03 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LC1LD_1RE---_1LG1LF_0LG1RB_1RA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3650_04 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD1RF_1LE1RA_1LB0LA_1RG---_0RB1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
