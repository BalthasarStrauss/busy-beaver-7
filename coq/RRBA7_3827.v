(* RRBA7_3827.v — 5 machine-checked BB(7) RRBA proofs (shard 3827) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3827_00 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LG_0RB0LC_1RF---_1RG0RD_1RA0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3827_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RA_1RF1LC_0LA0RF_1RG---_1LA0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3827_02 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RA_1LC---_1LA1LF_1LG0LA_1RG1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3827_03 : ~halts (TM_from_str "1RB0LF_1LC1LD_---1LA_1LF1RE_1RB0RD_0LE0LG_0RE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3827_04 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LG1LA_1LF1RE_1RB0RD_0LE0RB_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
