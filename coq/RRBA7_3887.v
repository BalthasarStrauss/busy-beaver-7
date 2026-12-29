(* RRBA7_3887.v — 5 machine-checked BB(7) RRBA proofs (shard 3887) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3887_00 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1RF_1LA0RB_0LA0LA_0RD0RG_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3887_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE0LD_0RB0RE_1LD0LF_1LC0LG_---1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3887_02 : ~halts (TM_from_str "1RB1LA_1LC1LD_1RD0LB_0RF1RE_0RA0RC_1RG0LE_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3887_03 : ~halts (TM_from_str "1RB1LC_0RC0LD_1LD0LA_1RE1RA_1RG1RF_1LD0RB_0RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3887_04 : ~halts (TM_from_str "1RB1LC_0RC1LA_1RD0LA_1LE0RG_---1LF_1RB1LG_1LD1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
