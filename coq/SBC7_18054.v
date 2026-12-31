(* SBC7_18054.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18054) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18054_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE1RF_0LB0RA_0RE0RG_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_18054_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LD_0LE0LB_0RA1RG_1RE1RF_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_18054_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_0LE1RF_1LC0LF_0RG0RA_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1011 d1a=1011 *)
Lemma sbc7_18054_03 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LD_0LE1RF_1LC0LF_0RG0RC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;1] [0;1;0;1] [1;0;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18054_04 : ~halts (TM_from_str "1RB---_1LC0RF_1RD1LC_1RG1RE_0LG1LF_0RD0LC_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18054_05 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0LB_0LG0RA_0RE0RE_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18054_06 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0LD_0LG0RA_0RE1RG_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18054_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0LD_0LG0RA_0RE1RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18054_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC1RB_0RA1RA_0LE1RG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100100 d1=101001 d1a=101 *)
Lemma sbc7_18054_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE0LE_1LC1LG_1RA0RG_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F F [0] [0] [1;0;1] [0] [1;0;0;1;0;0] [1;0;1;0;0;1] [1;1;0;1;0;0] [1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18054_10 : ~halts (TM_from_str "1RB---_1LC0RG_0LG0LD_0LE0RF_1RF0LF_0RA1RG_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18054_11 : ~halts (TM_from_str "1RB---_1LC0RG_0RB1LD_0RD0LE_1LF1LD_1RB1RC_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_18054_12 : ~halts (TM_from_str "1RB---_1LC0RG_0RD0LD_0LB1LE_1RF0LC_1RB1RF_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [0;1] [1] [0;0;1;1] [1;0;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18054_13 : ~halts (TM_from_str "1RB---_1LC0RG_0RD0LD_1LE0RA_0LF0LF_1RC0LB_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [0] [0] [1;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_18054_14 : ~halts (TM_from_str "1RB---_1LC0RG_0RD1RC_1RE1RF_0LF0RA_1LD1LG_0LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
