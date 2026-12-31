(* SBC7_12518.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12518) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12518_00 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12518_01 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12518_02 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12518_03 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12518_04 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12518_05 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12518_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12518_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12518_08 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12518_09 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12518_10 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RC1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12518_11 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12518_12 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12518_13 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12518_14 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1RC0LE_1LD0LC_0RC---_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
