(* RRBA7_3974.v — 5 machine-checked BB(7) RRBA proofs (shard 3974) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3974_00 : ~halts (TM_from_str "1RB0LG_0LB0RC_1RD1RB_1LE1RF_1LA0LD_1LE0RA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3974_01 : ~halts (TM_from_str "1RB0LG_0RC0LF_1LD0RA_0LE---_1RF1LC_1RF1RA_0LB0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3974_02 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_0LC1LF_1RA1LA_1RB0RA_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3974_03 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD1LC_1LA1LD_1RF1RB_0LC1LB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3974_04 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0RF_1RA0LE_0LD0LC_0RG---_1LD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
