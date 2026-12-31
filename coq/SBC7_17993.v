(* SBC7_17993.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17993) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011011 d1a=01 *)
Lemma sbc7_17993_00 : ~halts (TM_from_str "1RB---_1RC0RB_0LD0RF_1RG1LE_0LC0LF_0RE1LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_17993_01 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RE_1LB1LE_0RG0LF_0LD1LA_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17993_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_1RD0LC_0RG0RA_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17993_03 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0LG0LE_1LD1RF_0RF0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17993_04 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF1LE_1RD0LC_0LC1LA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_17993_05 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1RF1LE_0LC0LC_1RC0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17993_06 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1RF1LE_1RD0LC_1LF0RB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0000 d1a=0011 *)
Lemma sbc7_17993_07 : ~halts (TM_from_str "1RB---_1RC0RB_1RD1RF_1LE1RB_0LA1LF_1LB0LG_0RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [0] [1;0] [0] [0;1;0;0] [0;0;0;0] [1;0;1;0] [0;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_17993_08 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0RB_1LE1RE_0LF0RB_0LA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B E [0] [0] [1] [0] [1;0;0;0] [1;0;1;1] [1;1;0;1] [1;0;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17993_09 : ~halts (TM_from_str "1RB---_1RC0RD_0LB0RC_0RE0LF_1RF1RG_0LG0RA_1LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_17993_10 : ~halts (TM_from_str "1RB---_1RC0RD_0LB1RC_0RE0LF_1RF1RG_0LG0RA_1LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17993_11 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RG_0LG1RE_1LD1LF_0RD0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17993_12 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RG_0LG1RE_1LE0LF_1LD1RC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17993_13 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RG_0LG1RE_1LF1RC_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17993_14 : ~halts (TM_from_str "1RB---_1RC0RD_1LD1RF_1RG0LE_1LD0LF_0RB0RA_1RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
