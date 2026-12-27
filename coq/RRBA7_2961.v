(* RRBA7_2961.v — 5 machine-checked BB(7) RRBA proofs (shard 2961) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_2961_00 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0LC_1LE0LB_1LA0RF_0RE0LG_1LF---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_2961_01 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LF0LD_1LE1LC_0LF0RE_1RA1LG_---1LA") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_2961_02 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RD1RC_1RE0RA_1LB0RF_1LB1LE_0RC---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2961_03 : ~halts (TM_from_str "1RB---_1RC1LB_1LD0RB_1LE0LD_0RF1LD_1RG1LF_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_2961_04 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RB_0LE0RE_1RG1LF_1LE0LF_1RA0RG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
