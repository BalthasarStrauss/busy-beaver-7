(* SBC7_18118.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18118) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18118_00 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RE_1LC0LE_1LF0RF_1RG0LD_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_18118_01 : ~halts (TM_from_str "1RB---_1RC0LD_1LB1RF_0LE1RC_1RA0RG_0RB1RE_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_18118_02 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RE_1LC0LE_1LF0RF_1RG0LD_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_18118_03 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RF_1RC0LD_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_18118_04 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RF_1LE0LD_0LF0LG_0RA0LF_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A B [1] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18118_05 : ~halts (TM_from_str "1RB---_1RC0RB_0LD1RG_0RF1RE_1LF1RD_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18118_06 : ~halts (TM_from_str "1RB---_1RC0RB_0RD0RG_1LE0LC_1LF0LA_1RB0LD_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18118_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_0LC0RD_0RG0RA_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18118_08 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_1RD0LC_0LG0RA_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18118_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_1RG0LC_0RE0RA_1LC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18118_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RD0LE_1LF1RD_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18118_11 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0LG_0LE0RA_1LF0LC_1RD1RG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18118_12 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0RG_1LE1RE_0LF0LF_1RB1LD_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [1] [0] [1;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18118_13 : ~halts (TM_from_str "1RB---_1RC0RC_1RD1RB_1RE0LG_0RF1LE_1LC1RG_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C B [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18118_14 : ~halts (TM_from_str "1RB---_1RC0RD_0LD1RG_0LG1RE_1LF1RE_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
