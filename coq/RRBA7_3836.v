(* RRBA7_3836.v — 5 machine-checked BB(7) RRBA proofs (shard 3836) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3836_00 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RB1LD_0RE0LF_1LF1RA_0LA0LG_0RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3836_01 : ~halts (TM_from_str "1RB0LC_1LC0RB_0LE1LD_1RB0LA_0RA0LF_1RG0LG_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3836_02 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LD0RB_0RE---_1LF1RE_1LB1LG_1LA0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3836_03 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RB_0LF1LE_1RG0RF_1LE0LC_1RA0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3836_04 : ~halts (TM_from_str "1RB0LB_1RC1RC_0LD0RF_1RF1LE_1LA0LD_0RE1RG_1LA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
