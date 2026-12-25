(* RRBA7_492.v — 5 machine-checked BB(7) RRBA proofs (shard 492) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_492_00 : ~halts (TM_from_str "1RB1LG_1LC0RB_1RF0LD_1LE0LE_1LA1LD_1LE1RF_0LC---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_492_01 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LD0LC_0RE0RA_1LA1RD_1RA1RG_0RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_492_02 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD---_1RE1LD_1RF0RA_---1RE_0RE0RA") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_492_03 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1LG_0LE1LG_1LF0RA_0LA1LC_0RE0RD") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_492_04 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD---_1LF0LE_0RG1LD_1RA1LD_1LG0LF") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
