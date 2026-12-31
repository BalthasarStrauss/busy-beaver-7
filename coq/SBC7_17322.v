(* SBC7_17322.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17322) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17322_00 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RF1RD_0RE1LD_0RA0LB_---1RA_0LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_17322_01 : ~halts (TM_from_str "1RB1RG_1LC1RF_---1RD_0LB1LE_0LF0LF_1LG0LD_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17322_02 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0RD_0RB0LB_1RD0RF_0LA1RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17322_03 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LE0RD_0RB0LB_1RD1RB_0RC1LA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17322_04 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LF0LD_1RE0LE_0RB---_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17322_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD0LD_1RE0LA_0RB---_0RG0LD_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17322_06 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RD0RD_0RB1LE_0LF0RA_1RD0LD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17322_07 : ~halts (TM_from_str "1RB1RG_1LC1RF_0RF0LD_1RE0LA_0RB---_0RG0LA_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17322_08 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_0LE---_0LB0RE_0RA0RB_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17322_09 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_0LE---_1LC0RD_0RA0RB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17322_10 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_0LE---_1LC0RD_0RA0RB_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_17322_11 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LA0LD_1RE1LC_0RC---_0RG0RE_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_17322_12 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA0LD_0LE---_1LA1LC_0RG0RD_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_17322_13 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA0LD_0LE---_1LA1LC_0RG0RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;0;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17322_14 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA0LD_0LE1LC_1RC1RA_0RE1RB_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.
