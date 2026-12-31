(* SBC7_11390.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11390) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11390_00 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LD_1RF1LE_1LC1RC_0RG0RF_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11390_01 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LD_1RF1LE_1LC1RC_0RG0RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11390_02 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LD_1RF1LE_1LC1RC_0RG0RF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11390_03 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LD_1RF1LE_1LC1RC_0RG0RF_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_11390_04 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LD_1RF1LE_1LC1RC_1RG0RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_11390_05 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LD_1RF1LE_1LC1RC_1RG0RF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11390_06 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LE_1RF1LE_1LC1RC_0RG0RF_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11390_07 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LE_1RF1LE_1LC1RC_0RG0RF_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11390_08 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LE_1RF1LE_1LC1RC_0RG0RF_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11390_09 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LE_1RF1LE_1LC1RC_0RG0RF_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;1;0;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_11390_10 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LE_1RG1LC_0RF0LE_1RC0RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_11390_11 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LE_1RG1LC_0RF1LC_1RC0RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D G D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_11390_12 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0LE_1RG1LC_0RF1RC_1RC0RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C A G (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11390_13 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0RE_1RE0RC_1LF0RA_0RG0LF_1LE1LD") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11390_14 : ~halts (TM_from_str "1RB1RD_1RC---_0LD0RE_1RE1LC_0RF0LB_1LC1RG_0RC0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
