(* SBC7_2391.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2391) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2391_00 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RC1LE_0RA1RF_0RC0LG_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=101 d1a=101 *)
Lemma sbc7_2391_01 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RC1LE_0RC1LC_---1RG_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;0;1] [1;1;1] [1;0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=101 d1a=101 *)
Lemma sbc7_2391_02 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RC1LE_0RC1LC_---1RG_0LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;0;1] [1;1;1] [1;0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2391_03 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RC1LE_0RE0LC_0RC0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2391_04 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RC1LE_0RE0LC_0RC0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2391_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RC1LE_0RE0LC_0RC1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=101 d1a=- *)
Lemma sbc7_2391_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RC1LE_0RF1LC_---1RG_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;0;1] [1;1;1] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2391_07 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_0LF0RA_0RC1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2391_08 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LB1RG_0RE0LC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2391_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LC0RA_0RG---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2391_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LC0RA_0RG---_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2391_11 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LC0RA_0RG---_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2391_12 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LC1LF_0RC0RG_---1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2391_13 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LE0RA_0RG---_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2391_14 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0RA_1RE0LD_1LE0RA_0RG---_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
