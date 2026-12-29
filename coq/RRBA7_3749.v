(* RRBA7_3749.v — 5 machine-checked BB(7) RRBA proofs (shard 3749) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3749_00 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LA_1RE1RA_1RC1RF_0RG0RB_1LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3749_01 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_1LE0LB_0LA0LF_0LD1LC_1RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3749_02 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LD1LA_0RE0LF_1RB0LC_1RG0LG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3749_03 : ~halts (TM_from_str "1RB0RA_1RC0LE_1LD0RF_1RA0LE_0LD0LC_0RG---_1LD1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3749_04 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LC_1RE0LC_0LA---_1LG0RB_1LC1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
