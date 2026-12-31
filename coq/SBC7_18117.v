(* SBC7_18117.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18117) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18117_00 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0RD_1RA1RE_1RF0RC_0LF0LG_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18117_01 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB0RA_0RG0RA_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18117_02 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD0LG_0RC1RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18117_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LB_1RD1RB_0RC1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18117_04 : ~halts (TM_from_str "1RB---_1LC1RF_0LE0RD_0RB0LD_1RD0LD_1LF1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18117_05 : ~halts (TM_from_str "1RB---_1LC1RF_0LG0RD_0RB0LE_0LF---_0RC0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18117_06 : ~halts (TM_from_str "1RB---_1LC1RF_1LA0LD_0LE1LC_1LC0RG_1RE1RF_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_18117_07 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LB_0LE1RD_0RA0RD_1LC0RG_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010110 d1=110110 d1a=- *)
Lemma sbc7_18117_08 : ~halts (TM_from_str "1RB---_1LC1RF_1LD0LB_0LE1RD_0RA0RD_1LC0RG_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D G [1] [1] [0;1;1] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18117_09 : ~halts (TM_from_str "1RB---_1LC1RF_1RF1LD_0RE0LD_1RD0LB_0RG0RA_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_18117_10 : ~halts (TM_from_str "1RB---_1LC1RG_0LG0LD_1LE1LC_1RF1RC_1RD1RA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18117_11 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1LC1RE_0RC0RF_1RB0RG_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18117_12 : ~halts (TM_from_str "1RB---_1LC1RG_1RF0LD_0LE1LC_0RB1RF_1LB1RA_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18117_13 : ~halts (TM_from_str "1RB---_1RC0LA_0RD0LD_1RE0RA_0LF0RG_1RA1LG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=110 d1a=- *)
Lemma sbc7_18117_14 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0LF_0RE0RB_1LE1RC_1LC1LG_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [0] [0] [1;0;0] [1;1;0] [0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
