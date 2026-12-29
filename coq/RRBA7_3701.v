(* RRBA7_3701.v — 5 machine-checked BB(7) RRBA proofs (shard 3701) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3701_00 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RF1LD_1LE0LC_1LB---_0LC0RG_0RG1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3701_01 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LF1LD_1RA0LC_0RA0RG_1RB0LE_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3701_02 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD0LC_1LE0RF_1RB0LG_0RB0RE_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3701_03 : ~halts (TM_from_str "1RB1RF_1RC0RE_0RD0RA_0LE---_0LA1LA_1LF0LG_0LA1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3701_04 : ~halts (TM_from_str "1RB---_0RC0LC_1RD0LG_1LE1RC_1LA0LF_0RF1LC_1RF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
