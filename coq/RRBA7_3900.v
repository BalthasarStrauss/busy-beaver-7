(* RRBA7_3900.v — 5 machine-checked BB(7) RRBA proofs (shard 3900) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3900_00 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0RB_1RA0LC_1RF---_0RG0RG_1LC1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3900_01 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD0RB_1LE1RB_0RD1LF_1LG---_0LA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3900_02 : ~halts (TM_from_str "1RB1LC_0RC1LA_0LD0LA_1RE0LG_1LF1RF_1LB0RE_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3900_03 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0LA_1RB1RA_1LD0RF_0RC0RG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3900_04 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD1LE_---1RE_1LC0LF_1RB1LA_1RF1RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
