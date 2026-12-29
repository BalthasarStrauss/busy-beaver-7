(* RRBA7_3864.v — 5 machine-checked BB(7) RRBA proofs (shard 3864) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3864_00 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LB1LD_1LE1RE_0RA0LD_1RG0LC_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3864_01 : ~halts (TM_from_str "1RB1RC_1LC---_0RD0LC_1RE1RC_0LG1RF_1RA0LD_1RF1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3864_02 : ~halts (TM_from_str "1RB1RC_1RC0RE_0RD0RF_1LA0LF_1RD---_1RG0LB_1LG0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3864_03 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_1LE1LD_0RF0LF_0LD1LB_---1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3864_04 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD1LB_---0RE_1RG1RF_1RA0RF_1RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
