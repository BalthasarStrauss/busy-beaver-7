(* RRBA7_3757.v — 5 machine-checked BB(7) RRBA proofs (shard 3757) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3757_00 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LE1LD_1LA0RE_0RA1LF_0LG---_0RB0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3757_01 : ~halts (TM_from_str "1RB1RC_0RC0RE_1RD1RF_1LD0LE_1LF1RG_1RA0LF_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3757_02 : ~halts (TM_from_str "1RB1RC_1LC1RE_0LG1LD_1RE0LD_1RA0RF_0RB0RE_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3757_03 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LD1LB_1RE0LC_1LF0RA_0LC1LG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3757_04 : ~halts (TM_from_str "1RB---_1LC0RD_1RD0LC_0LE0RG_1RA0RF_1LB0RD_0LG1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
