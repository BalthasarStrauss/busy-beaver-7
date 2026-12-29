(* RRBA7_3828.v — 5 machine-checked BB(7) RRBA proofs (shard 3828) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3828_00 : ~halts (TM_from_str "1RB0RA_0LC1RF_1LF1LD_1RE0LG_0LF0RD_0RA0LC_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3828_01 : ~halts (TM_from_str "1RB0RB_0LC1RF_1RD1LC_1RA0LE_0RD1LE_1RG0LD_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3828_02 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RD0LB_1LF0RE_1RA0LB_1LB---_0RC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3828_03 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD0RB_---0LE_1LA1LF_1RG0LE_0LF0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3828_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LE0LD_0RC1RD_0LF1LG_1LA1RF_0LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
