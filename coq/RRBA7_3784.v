(* RRBA7_3784.v — 5 machine-checked BB(7) RRBA proofs (shard 3784) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3784_00 : ~halts (TM_from_str "1RB1RF_0LC1RC_1LA0RD_0RE0RG_1LA0LF_1RD1LE_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3784_01 : ~halts (TM_from_str "1RB1RF_1RC0RG_0RD0RA_0LE---_0LA1LG_1LF0LE_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3784_02 : ~halts (TM_from_str "1RB---_0LC0RG_1LE1RD_1RC1RD_1RG0LF_1LB0LF_1RG0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3784_03 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LB_0RE0RG_1LF0LA_1LB0LD_1LE1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3784_04 : ~halts (TM_from_str "1RB---_1LC1LE_1RD0LC_0RE1RA_0LB1RF_0RG0RD_0RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
