(* SBC7_16602.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16602) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16602_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RF0LD_1RE0LF_1RA1RG_1LC1RF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_16602_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RG1LD_1LA0RG_1RA1RF_0LA0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_16602_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RG1LD_1LA0RG_1RA1RF_0LG0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=101 *)
Lemma sbc7_16602_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RG1LD_1LA0RG_1RA1RF_1LD0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=01 *)
Lemma sbc7_16602_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RG1LD_1LA0RG_1RA1RF_1RB0RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16602_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA0LA_0RF0LB_0LD0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16602_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA0LA_1RF0LB_1RB1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16602_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LD1LB_1RA1RB_1RF0LB_0LA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_16602_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LG0LD_0LE0LE_0RF0RC_1LB---_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [0] [0;1;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_16602_09 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RA0LD_1LB0LE_1LF0RC_1LG1RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001100 d1a=- *)
Lemma sbc7_16602_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RA0LD_1LB1LE_1LF0RC_1LG---_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [1] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;0] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001100 d1a=- *)
Lemma sbc7_16602_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RA0LD_1LB1LE_1LF0RC_1LG---_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A B [1] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;0] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16602_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RA0LD_1LB1RB_0RC0RF_0RG0RD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16602_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RA0LD_1LB1RB_0RC0RF_1RD0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16602_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RA0LD_1LB1RB_0RC0RF_1RG0RD_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.
