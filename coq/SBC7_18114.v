(* SBC7_18114.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18114) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18114_00 : ~halts (TM_from_str "1RB---_1LC0RE_1RE0LD_0LB1RB_0RG1RF_1RA0LB_1RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_18114_01 : ~halts (TM_from_str "1RB---_1LC0RE_1RF0LD_1LE0RF_0LC0LB_1RG1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18114_02 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_0LE0LB_1RC0LC_1RG0RA_1RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18114_03 : ~halts (TM_from_str "1RB---_1LC0RF_0RA0LD_0LE0LB_1RC0LC_1RG0RG_1RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=101 *)
Lemma sbc7_18114_04 : ~halts (TM_from_str "1RB---_1LC0RF_0RE0LD_0LE0LB_1RE1RB_1RG1RA_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18114_05 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE0LC_0LG0RA_0RE1RD_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18114_06 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE0LC_0LG0RA_0RE1RD_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18114_07 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE0LC_0LG0RA_0RE1RD_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_18114_08 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LD_0LE0LB_0RA1RG_1RE1RF_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_18114_09 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LD_0LE0LB_0RA1RG_1RE1RF_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [0;1;1] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18114_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RA0LD_0LE1RB_1RC1RB_1RB1RG_0RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18114_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RB1LD_1RC0LE_1LC1RG_1RE0RF_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18114_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RD1LC_1RG1RE_0LG1LF_0RD0LC_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_18114_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RE0LD_1LC0RA_0LB1LF_1RG0LC_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18114_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LE0LB_0LB0RF_1RB0RA_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
