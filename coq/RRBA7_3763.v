(* RRBA7_3763.v — 5 machine-checked BB(7) RRBA proofs (shard 3763) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3763_00 : ~halts (TM_from_str "1RB0RE_0LC0RA_---0LD_1LE1RG_1LF0LD_1RE1LD_0RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3763_01 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RD_0LA0RB_0LF1LD_1LA0LD_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3763_02 : ~halts (TM_from_str "1RB1RF_1RC1RB_0LD0RA_1LE1LE_1LF1LA_0RG0LD_---1RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3763_03 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LD_1RE0LD_0LF0RG_1RA0RB_0LG1RF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3763_04 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RF0RD_1LG0LE_1LB0RC_0RE1LA_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
