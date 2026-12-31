(* SBC7_18634.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18634) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18634_00 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD0LC_1RE1RB_0RF0RE_1RB---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18634_01 : ~halts (TM_from_str "1RB0LE_1LC0RG_0LD0LC_1RE1RB_0RF0RE_1RB---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18634_02 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RA0LD_0LB0LA_1RE1RF_1RB---_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18634_03 : ~halts (TM_from_str "1RB0LE_1LC1LB_1RE1LD_0RA0RF_1LA1RF_1RD1RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18634_04 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LD0LD_1RA0LG_---0RF_0RA1RD_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18634_05 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LD0LD_1RA0LG_---0RF_0RA1RD_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18634_06 : ~halts (TM_from_str "1RB0LE_1LC1RC_---1RD_1RF0RE_1LF1RF_1LA0RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18634_07 : ~halts (TM_from_str "1RB0LE_1LC1RC_0RG1LD_1RA1RE_---0LF_1RD1LC_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18634_08 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RD1LD_0RA0RF_1LA1RE_1RD1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_18634_09 : ~halts (TM_from_str "1RB0LE_1LC1RD_---0LD_1RA1LE_0LG0RF_0RA0LB_1LD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [1] [1;0] [1] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18634_10 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD0LD_1RE0LA_0RB0LF_---0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18634_11 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD0LD_1RE0LA_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18634_12 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD0LD_1RE0LA_0RB0LF_0RG0RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18634_13 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD0LD_1RE0LA_0RB0RF_0LF0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18634_14 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LD0LD_1RE0LA_0RB1LF_---0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
