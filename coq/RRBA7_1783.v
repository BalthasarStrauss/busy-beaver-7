(* RRBA7_1783.v — 5 machine-checked BB(7) RRBA proofs (shard 1783) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_1783_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RD1LD_1LG1RE_1LF1RB_---1LB_1RD0LF") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1783_01 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LD0RF_1RA0LE_---1LC_0RG0LC_1RB1LG") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1783_02 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD1RF_0LA1LD_1RF0LC_1RG1RA_0LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_1783_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0RB0LE_1LF---_1RA0LG_0LC1LC") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_1783_04 : ~halts (TM_from_str "1RB0LE_0LC0RF_---1LD_1LE1RG_1LA0LG_0RB1RD_0RD0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
