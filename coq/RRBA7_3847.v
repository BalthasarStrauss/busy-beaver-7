(* RRBA7_3847.v — 5 machine-checked BB(7) RRBA proofs (shard 3847) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3847_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LD_1RF1LC_0RG0RF_0RC0LA_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3847_01 : ~halts (TM_from_str "1RB0LG_1LC1RF_---1LD_0LE0RB_1LA1LE_1RD0RF_0LE1RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3847_02 : ~halts (TM_from_str "1RB0RC_0LC0RA_---0LD_1LE1RG_1LF0LD_1RE1LD_0RB0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3847_03 : ~halts (TM_from_str "1RB0RE_1LC1LE_0RA1LD_1LB0LF_1LF1RA_0LA0LG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RF_k4_n0_10k mir=False *)
Lemma rrba_3847_04 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD0RB_0LE1LB_1LF0RG_1LB---_1RA0LA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 4%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
