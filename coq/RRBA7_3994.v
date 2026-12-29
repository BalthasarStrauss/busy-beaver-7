(* RRBA7_3994.v — 5 machine-checked BB(7) RRBA proofs (shard 3994) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3994_00 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD0RB_0LE1LB_1LF0RG_0RB---_1RA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3994_01 : ~halts (TM_from_str "1RB1LC_1RC0LB_1LD0RG_1LB0RE_1LD1LF_1LE0LE_---1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3994_02 : ~halts (TM_from_str "1RB1LC_1RC0RB_1LD0LG_0LE1LE_1RG0LF_0LE---_1LG1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3994_03 : ~halts (TM_from_str "1RB1LC_1RC1RG_0LD0LE_1RB1RE_0LF0RB_---1LA_0RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3994_04 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LF0RB_1RD0RF_1LA0LG_1LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
