(* SBC7_18923.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18923) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18923_00 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RB0LD_1LB---_0RA0LF_1RC1LG_0LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E C [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18923_01 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RG0LD_0LE0LC_1RF0LG_0RA---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [0] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18923_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RG0LD_0LE0LG_1RF0LG_0RA---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18923_03 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RG0LD_0LE1LB_1RF0LG_0RA---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18923_04 : ~halts (TM_from_str "1RB0RC_1LC1RE_0RG0LD_0LE1RD_1RF0LG_0RA---_1RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110011 d1=110111 d1a=101 *)
Lemma sbc7_18923_05 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_0LE0LG_1RF0LG_0RA---_1RG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [1] [0;0;1] [1] [1;1;0;0;1;1] [1;1;0;1;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18923_06 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RD0LB_0RA1RA_1LC0RF_1RA0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18923_07 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RD0LB_1RA1RA_0LF0RG_---1RB_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18923_08 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RD0LB_1RA1RA_1LC0RF_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18923_09 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD1RD_1RE0LE_0RB0LC_0RG---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18923_10 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LE0LD_1LC1RD_0RA1LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18923_11 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LE0RD_0RB0LD_1RD0LA_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18923_12 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LE1LD_0RD0LB_0RA1LB_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18923_13 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LF0RD_0RB0RE_0LB---_1RG0LD_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18923_14 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LF0RD_0RB1RE_1LA---_1RG0LG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
