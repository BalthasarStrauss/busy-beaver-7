(* RRBA7_3903.v — 5 machine-checked BB(7) RRBA proofs (shard 3903) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3903_00 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RB1LD_1RA0LE_1LC0LF_0RA1RG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3903_01 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0RA_1LE1LC_1LF0LD_1RG0LG_---1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3903_02 : ~halts (TM_from_str "1RB1RC_1LC1RF_0RG0LD_0LE---_1RF0LC_0RA0LE_1LD0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3903_03 : ~halts (TM_from_str "1RB1RD_0RC1RC_1LA0RF_1RF1LE_1LA0LD_0RE0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3903_04 : ~halts (TM_from_str "1RB1RD_1RC1RC_1LA0RF_1RF1LE_1LA0LD_0RE0RG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
