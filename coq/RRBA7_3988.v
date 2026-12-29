(* RRBA7_3988.v — 5 machine-checked BB(7) RRBA proofs (shard 3988) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3988_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RF_---1RE_1LB1LC_1RG0LE_0RC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3988_01 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0LC_1RF0RE_1RD0RG_1LC1RD_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3988_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LD1LE_1RE1LC_0RF1RA_1LF1RA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3988_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LF1LD_0RE0LG_0RB0LB_0RA0RA_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3988_04 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LA_1RE0LC_0RE1LA_0LG0RA_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
