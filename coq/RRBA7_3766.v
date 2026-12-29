(* RRBA7_3766.v — 5 machine-checked BB(7) RRBA proofs (shard 3766) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3766_00 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_0RE0LA_0RF0RD_1LF1LB_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3766_01 : ~halts (TM_from_str "1RB0LG_0LC---_1RD1LC_1RG1RE_1RF0RD_1LG1RF_1RA0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3766_02 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RE0LD_1LC1LA_1RF0RE_1LF1RC_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3766_03 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD0RE_1LE1LC_1RA1LF_0LB---_0LD1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3766_04 : ~halts (TM_from_str "1RB0RC_0LA0LD_0RD1LB_1RE1RA_1LF0RC_1LB0LG_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
