(* SBC7_18061.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18061) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18061_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RC_0RB0RA_0LF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18061_01 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RC_0RB0RA_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18061_02 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF0LE_1LD1RE_0RB0RA_0LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18061_03 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF1LE_0RE0LC_0RB0RA_0LF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18061_04 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_0LF1LE_0RE0LC_0RB0RA_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18061_05 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RF_1RF0LE_0LF1LD_1LG1RA_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=110101 d1=100101 d1a=1 *)
Lemma sbc7_18061_06 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RC_1RE1RF_0LF0RA_1LB1LG_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C A [1] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_18061_07 : ~halts (TM_from_str "1RB---_1RC1LC_0RD1RC_1RE1RF_0LF0RA_1LG1LG_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D B [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18061_08 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RE_0LF0LC_1RF1RA_1LB1RG_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18061_09 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0RG_0LE1RF_0LB1LC_0RC1RA_0LF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18061_10 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LE_1RE0RF_1LC0LE_1RG0RD_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18061_11 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1LA1LE_0LC0RF_0LF0LC_0RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18061_12 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RG_1LA1LE_0LF0RF_1LD0LF_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_18061_13 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RG_1LF0LE_1RA0LC_0LB1RC_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18061_14 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RG_1LD0LE_0LF1LE_1RA1RC_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
