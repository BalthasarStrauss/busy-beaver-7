(* RRBA7_4051.v — 5 machine-checked BB(7) RRBA proofs (shard 4051) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4051_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1RD_0LA0LE_1RF0RG_0RD1LE_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4051_01 : ~halts (TM_from_str "1RB0LD_0RC---_1LD0RC_0RE0LF_1RC1RF_0LA0RG_1LE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4051_02 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF1LD_1LE1LB_1LF---_1RA1LG_0LF0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4051_03 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1RF_1LE1RD_0RD0LA_1RG1RF_1LD0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4051_04 : ~halts (TM_from_str "1RB0LE_0LC0RC_1LE0RD_0RB1LA_0LF1LG_1RG0RC_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
