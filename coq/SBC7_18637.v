(* SBC7_18637.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18637) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011000 d1=011001 d1a=- *)
Lemma sbc7_18637_00 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LG0LD_0RE1LB_0RB0RD_1RD0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D F [0] [0] [0;0;1] [0] [0;1;1;0;0;0] [0;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011000 d1=011001 d1a=- *)
Lemma sbc7_18637_01 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LG0LD_0RE1RG_0RB0RD_1RD0LA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D F [0] [0] [0;0;1] [0] [0;1;1;0;0;0] [0;1;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18637_02 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RD1LD_0RA0RF_1LA1RE_1RD0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18637_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RF1LD_0RA0RF_1LA1RE_1RD0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18637_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LA1LD_0RA0RF_1LA1RC_1RD1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18637_05 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_1LC0RG_0RD0RA_0RE0LF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18637_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_1LC1RG_0RD0RA_0RE0LF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_18637_07 : ~halts (TM_from_str "1RB0LE_1LC1RG_---0LD_1RE0LF_1RA1RD_1LE1LC_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [0] [0;1;0] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18637_08 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LA0RD_---0RE_0RB1LF_0LG0RD_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18637_09 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LA0RD_---0RE_0RB1LF_0LG1LG_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E G [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18637_10 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF0RD_0RC0LE_0RB---_1RE0LG_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_18637_11 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LF1RD_1LC0RE_1LC0RA_1RA0LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_18637_12 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RB_1RE0RG_1LF0LG_0LA0RG_0RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B G [1] [0] [0;0;1] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18637_13 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RF_1LA0RC_0LA1RD_1LF1RG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18637_14 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RF_1LA0RC_0LA1RD_1LF1RG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
