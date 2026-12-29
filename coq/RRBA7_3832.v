(* RRBA7_3832.v — 5 machine-checked BB(7) RRBA proofs (shard 3832) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3832_00 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1LD_1RE1LD_1LA0RE_0LC0LG_1LE0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3832_01 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RD0LC_0LE---_1RA1LE_0RG0RA_1RC0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3832_02 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA1LE_1LC1LA_1LD1LF_1LG0RF_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3832_03 : ~halts (TM_from_str "1RB0RC_0LC0RA_1LE0LD_1LC1RF_1RC1LD_0RG0RF_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3832_04 : ~halts (TM_from_str "1RB1RA_1LC0LB_1RD1LB_0LB0RE_1RA1RF_---0RG_1RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
