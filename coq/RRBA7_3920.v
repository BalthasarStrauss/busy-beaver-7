(* RRBA7_3920.v — 5 machine-checked BB(7) RRBA proofs (shard 3920) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3920_00 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0RA_1LA---_1LE0LF_1RD1LG_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3920_01 : ~halts (TM_from_str "1RB1RF_0RC0RD_1LD0LE_0LE---_0RA1LF_1RA0LG_1LD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3920_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_1RE1LF_0RA0RD_1RC0RG_---1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3920_03 : ~halts (TM_from_str "1RB1RF_1LC1RD_1RE1LD_0LC1RE_0RA0LE_0RG0RA_---0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3920_04 : ~halts (TM_from_str "1RB1RG_0RC0LA_1RD1RF_0LE0LB_1LB1LE_---1RA_1RD0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
