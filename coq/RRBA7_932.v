(* RRBA7_932.v — 5 machine-checked BB(7) RRBA proofs (shard 932) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RD2 mir=False *)
Lemma rrba_932_00 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RE_1LA0LF_1LG0RD_0LE---_0LB0RE") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_932_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RD_1LA0LE_1LD0LF_0LG1RA_0RB---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_932_02 : ~halts (TM_from_str "1RB1LB_1LC1RC_1RG1LD_0LE0RE_1RA0LF_0LC1LA_0RD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RD2 mir=False *)
Lemma rrba_932_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1LE0RF_1RD1LG_0RC0RF_1LD---") c0.
Proof. apply (rrba72_loop2_correct _ (0%nat, 16%nat) 1%nat 7%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.

(* RRBA RL2 mir=False *)
Lemma rrba_932_04 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RF0LD_1RE1LC_1RA1RG_0RC1RF_---1LB") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
