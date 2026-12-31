(* SBC7_13802.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13802) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13802_00 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC1RA_0RG---_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_13802_01 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RF_0RE1LE_0LC1RA_0RG---_1LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_13802_02 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RG_1LA0LE_0LC0RE_1RB---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13802_03 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RG_1LA1RE_0LA0RB_0LE---_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13802_04 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RG_1LA1RE_1LD0RB_0LA1RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13802_05 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LB_1LA0LE_0RB1RE_0RG0RA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13802_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LB_1LA0LE_0RB1RE_1RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13802_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LF_0RE0LB_0LA0RB_0LD0RG_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13802_08 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LG_1LC0RE_0LB0RF_0RB0LE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_13802_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RD_0RA0LE_1LC1LG_0LF1RA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_13802_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RD_0RA0LE_1LC1LG_1RB1RA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_13802_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RD_0RF0LE_1LC1LG_1RB1RA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [0;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13802_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RG_0LE1RD_0RA1LA_1RC---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13802_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD---_1LA1RE_1LA0RF_1RE1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13802_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RE_1LA0LE_0RG0LC_1LA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D A E [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.
