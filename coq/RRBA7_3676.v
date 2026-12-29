(* RRBA7_3676.v — 5 machine-checked BB(7) RRBA proofs (shard 3676) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3676_00 : ~halts (TM_from_str "1RB0RG_1RC0RF_1RD0RA_0LE---_1LF1LF_0LA1LA_1LD0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3676_01 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RE_1LB1LE_1LC0LG_1RG1LB_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3676_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD0RG_1LE---_0LC1LF_1LA1LG_1LD0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3676_03 : ~halts (TM_from_str "1RB---_0RC0LE_1RD1RA_1LB0LC_1LF0RB_1LG0RB_0LD1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3676_04 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0LD_0RB1RB_1LA0LB_1RF0RG_1RD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
