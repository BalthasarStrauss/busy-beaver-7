(* RRBA7_3651.v — 5 machine-checked BB(7) RRBA proofs (shard 3651) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3651_00 : ~halts (TM_from_str "1RB1LD_1LC0RB_1RF1LD_1LE0LC_1LA---_1LB1RG_1RB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3651_01 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1RD_1LE1LG_1LA1LF_0LD---_1LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3651_02 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RA1LD_0RA1LA_1LF---_0RD0LG_0LC0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3651_03 : ~halts (TM_from_str "1RB0LF_0LC1RD_1RE0RD_1LB1RC_0LF1RG_1RA1LA_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3651_04 : ~halts (TM_from_str "1RB0LC_0LC1RG_1RA0LD_1LE1RF_0LF---_1LA0RD_1RF1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
