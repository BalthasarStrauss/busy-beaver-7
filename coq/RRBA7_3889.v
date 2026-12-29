(* RRBA7_3889.v — 5 machine-checked BB(7) RRBA proofs (shard 3889) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3889_00 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0LE_1RE0LC_0LG1RF_0RD0RA_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3889_01 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0RD_0LA---_1RF0LG_1RB1RE_1LF0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3889_02 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0LC_1RA0LG_---1RF_0LA0RD_0LF0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3889_03 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD---_1RF1LE_1LC0LD_0LF0RG_1RA0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3889_04 : ~halts (TM_from_str "1RB1LG_0LC0RF_1RD1LC_0LF0LE_0LG1LD_1RA1RF_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
