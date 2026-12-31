(* SBC7_18058.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18058) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_18058_00 : ~halts (TM_from_str "1RB---_1RC0RA_0RD0RG_1LC0LE_1LF0RB_0LG0LD_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_18058_01 : ~halts (TM_from_str "1RB---_1RC0RA_1RD0RF_1LE0LF_0LG0RF_0RA1LE_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18058_02 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RB1LE_0LC1LF_0RG0RA_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18058_03 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RF_1RE1LE_0LC0LC_0RG0RA_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18058_04 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF1LE_1RD0LC_1LC1LA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18058_05 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF1LE_1RD0LC_1RA1LA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18058_06 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_0RF1LE_1RD0LC_1RB1LA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18058_07 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1LF1RE_0RF1LF_0LG0LD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18058_08 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1RF1LE_0LC0RD_1RC0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18058_09 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1RF1LE_1RD0LC_0RC0RB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18058_10 : ~halts (TM_from_str "1RB---_1RC0RB_1LD1RG_1RF1LE_1RD0LC_1LB0RB_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18058_11 : ~halts (TM_from_str "1RB---_1RC0RC_0RD0LE_1LB0RA_0LG1LF_1RD0RG_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B B D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18058_12 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RG_0LE0RA_1LF0RE_1RD0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_18058_13 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RG_1RE1RF_0LF0RA_1LD1LG_0LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_18058_14 : ~halts (TM_from_str "1RB---_1RC0RC_0RD1RG_1RE1RF_0LF0RA_1LD1LG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
