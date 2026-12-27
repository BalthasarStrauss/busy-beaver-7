(* RRBA7_2574.v — 5 machine-checked BB(7) RRBA proofs (shard 2574) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_2574_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RC0LD_1LA---_1RF0LE_1RD0RG_0RB1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2574_01 : ~halts (TM_from_str "1RB1RA_1LC1LA_0LF0LD_0RD1LE_0RB0LC_1RD0LG_0LC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2574_02 : ~halts (TM_from_str "1RB0LA_0RC1LA_0LD1RF_1LE0LD_1LA0RB_0RE0RG_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2574_03 : ~halts (TM_from_str "1RB0RB_1LC1RG_---1LD_0RE1LF_1RA1RD_1LE0RB_0LE0LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2574_04 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0LE_1RA0LC_1LF0RD_1LG1LD_1RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
