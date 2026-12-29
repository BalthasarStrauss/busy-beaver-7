(* RRBA7_3783.v — 5 machine-checked BB(7) RRBA proofs (shard 3783) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3783_00 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LD1LC_1LE0LG_0LF1RA_0RA---_1LB0LD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3783_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RD_0LA0RB_0LF1LD_1LA0LG_0LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3783_02 : ~halts (TM_from_str "1RB1LE_1LC1RE_0LG0LD_1LA1LD_1RF0LF_0RB1RF_---1LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3783_03 : ~halts (TM_from_str "1RB1RD_1RC1RD_0LA0RG_1LE---_0LA0LF_1RG1LE_0RE1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3783_04 : ~halts (TM_from_str "1RB1RE_0RC0RG_1LD0LA_1RA1RF_0LF0RB_0LC1LC_1LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
