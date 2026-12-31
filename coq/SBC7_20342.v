(* SBC7_20342.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20342) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20342_00 : ~halts (TM_from_str "1RB1RF_1RC1LG_1RD0RE_1LC0RB_0RD1LF_0LG---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20342_01 : ~halts (TM_from_str "1RB1RF_1RC1RB_0RD---_1RE0RG_1RF0LA_1LA0LG_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20342_02 : ~halts (TM_from_str "1RB1RF_1RC1RC_1LD0RA_1LB0LE_0RG0LC_0RG1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1] [1] [1;1;0;1] [1;0;0;1] [1;1;1;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20342_03 : ~halts (TM_from_str "1RB1RF_1RC1RD_0RD0RA_1LE0RC_0RF---_1LG0LF_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A C [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20342_04 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RA_0LF1LE_1LB0LE_0LE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20342_05 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LB0RA_1LF1LE_1LB0LE_0LE0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20342_06 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD---_0LE1LD_1RA1LD_0RA0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20342_07 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD---_0LE1LD_1RA1LD_0RA0RG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20342_08 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD---_0LE1LD_1RA1RC_0RA0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20342_09 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD---_1LF1RE_1LF1LG_1RG0LE_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20342_10 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD---_1RA1LE_0LD1LE_0RA0RG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20342_11 : ~halts (TM_from_str "1RB1RF_1RC1RF_0LD---_1RA1LE_0LD1LE_0RA0RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20342_12 : ~halts (TM_from_str "1RB1RF_1RC1RF_0RD---_0LE0RA_1LF1RE_1RD0LG_0RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20342_13 : ~halts (TM_from_str "1RB1RF_1RC1RF_0RD---_0LE0RA_1LF1RE_1RD0LG_0RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20342_14 : ~halts (TM_from_str "1RB1RF_1RC1RF_0RD---_0LE0RA_1LF1RE_1RD0LG_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
