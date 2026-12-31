(* SBC7_19048.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19048) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19048_00 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LD1RB_1RE0LF_0RB1LG_0RB0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19048_01 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LG0LD_1RA0LE_0RB0RF_0LB---_1LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_19048_02 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LG0LD_1RA0LE_0RB0RF_0LB---_1RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19048_03 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LG0LD_1RA0LE_0RB0RF_0LB---_1RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19048_04 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LG0LD_1RA0LE_0RB0RF_0LB---_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_19048_05 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LG0LD_1RA0LE_0RB1RF_0LG---_1RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19048_06 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RD0LD_1RE0LF_0RB1LG_1RB0LA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19048_07 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RD0LD_1RE0LF_0RB1LG_1RB0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19048_08 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RD0LD_1RE1LF_0RB1LG_0LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19048_09 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RF0LD_1RE0LF_0RB1LG_1RB0LA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19048_10 : ~halts (TM_from_str "1RB0RE_1LC1RD_0RF0LD_1RE0LF_0RB1LG_1RB0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19048_11 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LA1RD_1RE0RC_1RF0LG_0LE---_0RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19048_12 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LG0LD_1RA1LE_0RB0RF_---0LB_1LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19048_13 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RD0LB_1LC1RE_1LF1RG_---1LB_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19048_14 : ~halts (TM_from_str "1RB0RE_1LC1RD_1RD0LB_1LC1RE_1RF1RG_0RC0RE_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
