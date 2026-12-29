(* RRBA7_3679.v — 5 machine-checked BB(7) RRBA proofs (shard 3679) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3679_00 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD---_1RE0RA_1LF0RD_1LD1LG_1LF0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3679_01 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0LD_0LB1LC_0RA0LG_1RA0RD_---0LC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3679_02 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LA0LD_1RF1LC_1LA0RF_0RC0RG_0LE---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3679_03 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0LE_0RB0LC_1RF0LD_0RG1RE_1RA---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3679_04 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RE1RA_0LB1RF_0RG1RG_1LF0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
