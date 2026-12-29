(* RRBA7_3681.v — 5 machine-checked BB(7) RRBA proofs (shard 3681) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3681_00 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LC_0RE0LC_---0RA_0LG0LB_1LG1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3681_01 : ~halts (TM_from_str "1RB1RD_0LC1RF_1LA0LD_1RE1LC_0RC0RG_1LA0RE_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3681_02 : ~halts (TM_from_str "1RB1RE_1RC0RG_0RD0RA_0LE---_1LE0LF_0RD1LG_0LA1LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3681_03 : ~halts (TM_from_str "1RB1RG_0RC0LF_1LD1RG_1LE1LG_0RA0RB_1LC---_0RE0RC") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k5_n0_10k mir=False *)
Lemma rrba_3681_04 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RC_0LE0LD_0RF1LD_1RG0RA_0RB1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 5%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
