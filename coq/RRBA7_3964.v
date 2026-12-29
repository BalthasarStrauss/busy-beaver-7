(* RRBA7_3964.v — 5 machine-checked BB(7) RRBA proofs (shard 3964) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3964_00 : ~halts (TM_from_str "1RB1RD_1RC0RE_0LA0RG_1LE---_0LA0LF_1RA1LE_0RE1LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3964_01 : ~halts (TM_from_str "1RB1RE_0RC1RC_1RD0RD_1LA0RG_1LF1RE_0LA0LF_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3964_02 : ~halts (TM_from_str "1RB1RE_0RC1RD_1LA0LE_1LA0RF_1RB1LC_0RC0RG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3964_03 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LD1LB_1RE0LC_0LF0RA_---1LG_0LA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n1_10k mir=False *)
Lemma rrba_3964_04 : ~halts (TM_from_str "1RB1RE_1LC0LE_1LD1LB_1RE0LC_0LF0RA_1LG1LE_1RB---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
