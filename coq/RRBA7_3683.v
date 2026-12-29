(* RRBA7_3683.v — 5 machine-checked BB(7) RRBA proofs (shard 3683) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3683_00 : ~halts (TM_from_str "1RB0RC_0LC0RC_0LE1LD_1RA0LF_0RD1LE_0LG---_1LB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3683_01 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LA_1RE1RA_1RG1RF_1LD0RB_1LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3683_02 : ~halts (TM_from_str "1RB1LD_0RC0RA_0RD---_1RE0RA_1LF0LF_0LG0LE_1RA1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3683_03 : ~halts (TM_from_str "1RB1RB_0RC1RG_1LD0RG_1LE1LF_1RC1RE_1LC0LF_---0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3683_04 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RD0LC_0RE1RA_0LB1RF_0RG---_1LC0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
