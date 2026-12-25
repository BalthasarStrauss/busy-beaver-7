(* RRBA7_894.v — 5 machine-checked BB(7) RRBA proofs (shard 894) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_894_00 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RG0LD_1LE0LB_0RA1RE_1RG---_1LC1RE") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_894_01 : ~halts (TM_from_str "1RB0LE_0RC0LF_0LD1RF_1LA0RB_1RC0LA_0RD1RG_1LE---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_894_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD0LC_0LE1LG_1LF0RA_1RA---_0LC1RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_894_03 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1RA_0LE0RB_1RD1LF_1LE0LG_1LD0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_894_04 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LE0LD_0RB1LA_1RF0LF_0LG1LD_1RA---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
