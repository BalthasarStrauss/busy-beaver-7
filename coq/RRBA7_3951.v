(* RRBA7_3951.v — 5 machine-checked BB(7) RRBA proofs (shard 3951) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3951_00 : ~halts (TM_from_str "1RB---_1LC0RG_0LD1RD_0LF1LE_1LA0LC_1RG0RA_1RD1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3951_01 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF1LC_1RG0LD_1LA1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3951_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RB_1RE0LD_0LF0RA_1RA1LD_0RE0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3951_03 : ~halts (TM_from_str "1RB---_1RC1LF_1RD1LD_0LE0LG_1LA1LF_0LD0LB_0LB0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3951_04 : ~halts (TM_from_str "1RB0LA_0LB0RC_1RD1RB_1LE1RF_1LA0LD_1LE0RG_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
