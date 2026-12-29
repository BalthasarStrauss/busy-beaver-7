(* RRBA7_4185.v — 5 machine-checked BB(7) RRBA proofs (shard 4185) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4185_00 : ~halts (TM_from_str "1RB0RE_0RC1RA_0LD1LA_1LE1LF_0RB1RD_1LG0LC_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4185_01 : ~halts (TM_from_str "1RB0RE_1LC0RE_0RC0LD_1LE0LF_1RA0LB_1LD1LG_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4185_02 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD1LC_0RE0LF_0RF1RA_0LC1LG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4185_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LC_0RA1LB_1RD1RF_1RG1RA_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4185_04 : ~halts (TM_from_str "1RB0RE_1RC1RD_0RD0RA_1LE1LF_0LF0RG_0LA0LD_---0RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
