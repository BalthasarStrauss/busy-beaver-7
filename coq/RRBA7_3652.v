(* RRBA7_3652.v — 5 machine-checked BB(7) RRBA proofs (shard 3652) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3652_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LB0LC_1LE0RD_0LF0LE_0RA1LG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3652_01 : ~halts (TM_from_str "1RB1LG_0LC1LA_0RE1LD_0LE---_1RF0LB_1LB0RF_1LE0RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3652_02 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD0LC_0RA1LC_0RF1RA_0RB0RG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3652_03 : ~halts (TM_from_str "1RB---_1RC1LC_1RD0RB_1LE1RG_1LF0LE_1LA1LG_0LC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3652_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RG_1RE1LD_1LA0LC_0LB1LC_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
