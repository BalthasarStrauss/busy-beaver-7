(* RRBA7_3765.v — 5 machine-checked BB(7) RRBA proofs (shard 3765) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3765_00 : ~halts (TM_from_str "1RB0RE_1LC0RE_0RA1LD_0RE0LF_1LF1RA_0LA0LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3765_01 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LE0RD_---1LC_1RF0LF_0LA1LA_1LF1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3765_02 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1RE_0LB0LE_0LB1RF_0RG---_0RA1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3765_03 : ~halts (TM_from_str "1RB1RE_0LC0RA_1LD0LC_1RD1LB_1LF0RG_0RB0LE_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3765_04 : ~halts (TM_from_str "1RB1RF_1RC1RB_0LD0RA_1LF1LE_1LF1LA_0RG0LD_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
