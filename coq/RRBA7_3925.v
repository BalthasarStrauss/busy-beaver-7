(* RRBA7_3925.v — 5 machine-checked BB(7) RRBA proofs (shard 3925) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3925_00 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LA_1RE0LC_0RE1LA_0LG0RE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3925_01 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1RE0LC_0RE1LF_0RC---_0LF0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3925_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1LA0LC_1RF0RA_1LD1LF_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3925_03 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RD_0RB1RE_1LF---_0LD1RG_1LF1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3925_04 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LD1LC_0RE0LG_1RB1RF_---1RG_1RD1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
