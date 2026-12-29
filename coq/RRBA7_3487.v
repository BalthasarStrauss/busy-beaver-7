(* RRBA7_3487.v — 5 machine-checked BB(7) RRBA proofs (shard 3487) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD3 mir=False *)
Lemma rrba_3487_00 : ~halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1RE0RA_1LF0RE_1LC0LF_0RD0LB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 2%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3487_01 : ~halts (TM_from_str "1RB1LG_1RC0RB_0LD0RA_1LA0LE_1LC0LF_1RE---_1LD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3487_02 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_0RA1LD_1LC0LC_1RA0RG_---1RB") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RC4_NS0 mir=False *)
Lemma rrba_3487_03 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LA1LD_1LE1RB_1RA0LB_---1LC_1LC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 0%nat 6%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_3487_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RA0LD_0RE---_0LF1RA_1LG0LF_0LB1LE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
