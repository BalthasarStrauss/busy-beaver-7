(* RRBA7_3675.v — 5 machine-checked BB(7) RRBA proofs (shard 3675) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3675_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LD1LB_1LA1LC_1RF1LG_1RD0RF_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3675_01 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_0LE0RB_1LA1LE_1RD0RF_0LE1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3675_02 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LA0RF_1RF1LE_1LA0LD_0RE0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3675_03 : ~halts (TM_from_str "1RB---_0LC0RB_0RD1LC_0RF1LE_1LF1RB_1RE0LG_0LA1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3675_04 : ~halts (TM_from_str "1RB0RD_1LC---_0RA1RD_1RC0LE_0RA1LF_0LG0LA_1LE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
