(* RRBA7_3674.v — 5 machine-checked BB(7) RRBA proofs (shard 3674) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3674_00 : ~halts (TM_from_str "1RB1RA_0RC0RA_0LD1RC_0LE1LE_1LG0LF_1LB1LF_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3674_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1RD0RA_0LE---_1LF0RD_0LA1LA_1LG0LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3674_02 : ~halts (TM_from_str "1RB---_1LC0RB_1LF1LD_1LE0RD_1LA1RC_0LC1LG_1RD1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3674_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LC_0RE1LG_0RG1RB_1RE0LD_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3674_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD0LC_0RE1RC_0LB1RA_0LF0RG_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
