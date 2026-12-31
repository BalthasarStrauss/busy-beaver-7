(* SBC7_18979.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18979) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18979_00 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA1RG_---1LE_1RD1LF_1RA0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18979_01 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LA1RG_1LE0LD_0LF0LF_1LA0RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18979_02 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_0RG1LE_0LC1LF_0RA0LC_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18979_03 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_0RG1LE_1RE1LF_0RA0LC_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18979_04 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_1RB1LE_1RD0LC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18979_05 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_1RG1LE_0LC1LF_0RA0LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=111101 d1a=111 *)
Lemma sbc7_18979_06 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_1RG1LE_0LC1LF_0RA0LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=111101 d1a=111 *)
Lemma sbc7_18979_07 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_1RG1LE_1RE1LF_0RA0LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18979_08 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RG_0RF1LE_0LC1RF_---1LA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18979_09 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RG_0RF1LE_1RD0LC_---1LA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18979_10 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RG_1RF1LE_1RD0LC_---0RB_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18979_11 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LA---_1RA0RE_0LF1RA_1RE0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_18979_12 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LA0LD_0RE1RD_1LF1RG_0LC---_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_18979_13 : ~halts (TM_from_str "1RB0RD_1RC0RE_1RD1RA_0LE0LE_1RG1LF_1LB0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101011 d1=111011 d1a=11 *)
Lemma sbc7_18979_14 : ~halts (TM_from_str "1RB0RD_1RC0RF_0RD0LE_1LE---_1RF1LF_1RG0LC_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [0] [0] [1;0;0] [0] [1;0;1;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1] [1;0;1;1] 15000%N. Qed.
