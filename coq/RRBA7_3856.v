(* RRBA7_3856.v — 5 machine-checked BB(7) RRBA proofs (shard 3856) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3856_00 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LA_1RE1RA_1RC1RF_0RG0RB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3856_01 : ~halts (TM_from_str "1RB1LC_0RC0RE_1LD0LA_1RE1RA_1LG1RF_0RG0RB_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3856_02 : ~halts (TM_from_str "1RB1LD_0LC1LF_1LE0LD_1LC0RG_1LA0RE_0RA1RF_1LB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3856_03 : ~halts (TM_from_str "1RB1LD_0RC0RD_1RD0LC_0LE0RF_1LB1LC_1RG---_1LC0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3856_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_1LD1LC_0RE0LG_1RA0LD_---1RB_0LC1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
