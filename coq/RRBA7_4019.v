(* RRBA7_4019.v — 5 machine-checked BB(7) RRBA proofs (shard 4019) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4019_00 : ~halts (TM_from_str "1RB1RC_0RC0RE_0RD1LG_1LE0RB_0LE1RF_1LA0RD_---1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4019_01 : ~halts (TM_from_str "1RB1RC_1LC1LD_1RD0LC_0RE1RA_0LB1RF_0RG---_1LA0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4019_02 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LE1LD_1RE0RD_1LF0RE_1RA0LB_---0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_4019_03 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD1LE_0RG1RC_1LD0LF_1RA1LC_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_4019_04 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LD1LC_0RA0LF_---1RF_1RD1RG_1RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
