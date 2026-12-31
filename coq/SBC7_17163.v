(* SBC7_17163.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17163) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_00 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1LE1RA_1LC1RE_1RG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_01 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1RE1RA_1LC1RE_0RG0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_02 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1RE1RA_1LC1RE_1RG0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_03 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LE_1RE1RA_1LC1RE_1RG0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_04 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_0RE1RA_0LF---_0LC0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_05 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_0RE1RA_0LF---_1LG0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_06 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_0RE1RA_0LF---_1RG0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_07 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_0RE1RA_1RF---_1RG0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_08 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_1RE1RA_1LB---_1RG0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17163_09 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_1RE1RA_1LD---_0LC0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_10 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0LG_1RE1RA_1RF---_0LC0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17163_11 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD0RG_1LE0LC_0RB1LA_1RD0LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_12 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1LE_1LC1RA_0RF1LE_---0LG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_13 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1LE_1LE1RA_0RF1LE_---0LG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17163_14 : ~halts (TM_from_str "1RB1RF_0RC0RA_1RD1RA_1LE1RD_1RC0LD_0RG0LB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
