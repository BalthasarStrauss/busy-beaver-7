(* RRBA7_4197.v — 5 machine-checked BB(7) RRBA proofs (shard 4197) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4197_00 : ~halts (TM_from_str "1RB1RD_1LC---_1RD1RA_1LE0RC_1LC1LF_1LE0LG_1RD0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4197_01 : ~halts (TM_from_str "1RB1RD_1RC1RB_0LD0RF_1RC1LE_1LA0LD_0RB0RG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4197_02 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LD1LC_0RA1LB_1RC0RF_1RA1RE_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4197_03 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD0LC_0RA1LC_1RF1RA_1LB1RG_0RF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4197_04 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LC_0RA1LC_0RF1RA_0RB1RB_---0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
