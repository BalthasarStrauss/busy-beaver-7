(* RRBA7_3436.v — 5 machine-checked BB(7) RRBA proofs (shard 3436) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_3436_00 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LD0LB_1RE0LC_0RF0RG_0RA1RF_1LA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3436_01 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RC0LB_1RE0LD_1RG0RF_0RB1RB_0LF---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3436_02 : ~halts (TM_from_str "1RB---_0LB0RC_1RD0RA_0LE0RG_1LG1LF_1LG0LC_1RF1RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3436_03 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RF1LD_1LE0LG_0LC1LA_1RE0RA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3436_04 : ~halts (TM_from_str "1RB1LE_1RC1RE_0RD0RG_1LA---_1LF0RB_0LG0LE_1LD1LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
