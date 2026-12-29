(* RRBA7_4038.v — 5 machine-checked BB(7) RRBA proofs (shard 4038) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4038_00 : ~halts (TM_from_str "1RB1LA_0RC0RA_0LD1RE_1LE---_1RA1LF_0LG0LB_1LC0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4038_01 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RF1LD_1LE0LC_1LB---_0LC0RG_0RG1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4038_02 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD1LG_1LE1RE_0LF0LE_1LA1LF_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_4038_03 : ~halts (TM_from_str "1RB1LC_1LA0LF_1RD1RG_1RA1LE_---1LB_1LA0LD_0LB0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4038_04 : ~halts (TM_from_str "1RB1LC_1LA0RA_1LD1LF_0RE0RB_1RB1RE_0LB0LG_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
