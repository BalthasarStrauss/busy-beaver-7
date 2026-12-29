(* RRBA7_3997.v — 5 machine-checked BB(7) RRBA proofs (shard 3997) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3997_00 : ~halts (TM_from_str "1RB1RD_0RC1RE_1LC0RA_---1LE_0LC0LF_0LG1LA_1RG1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3997_01 : ~halts (TM_from_str "1RB1RD_1LC---_1LE1RD_0RF0RC_1LF1RF_0RA0RG_0RC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3997_02 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD1RB_0LD1LE_1RA0LF_1LG0LE_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3997_03 : ~halts (TM_from_str "1RB1RE_1LC0LA_1LD0LC_0LE0RG_1RD1RF_1RA---_0RD1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3997_04 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LD1LB_1RE0LC_0LF0RA_---1LG_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
