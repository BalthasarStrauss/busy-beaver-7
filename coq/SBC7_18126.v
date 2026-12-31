(* SBC7_18126.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18126) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18126_00 : ~halts (TM_from_str "1RB0LA_1LC1RC_0RA1LD_1LE0LC_1RF1RD_---0RG_0RG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18126_01 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LD0RB_0RG0RF_1LA0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18126_02 : ~halts (TM_from_str "1RB0LB_0LB1LC_1LD1LG_1RE0RB_1RB1RF_0RD0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18126_03 : ~halts (TM_from_str "1RB0LB_0LC0LD_0LE1LA_1RA0RE_1RF---_0RD0LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B B F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18126_04 : ~halts (TM_from_str "1RB0LB_0LC0LD_0LE1LA_1RA0RE_1RF0RG_0RD1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_18126_05 : ~halts (TM_from_str "1RB0LB_0LC0LD_0LG1LA_1RA0RE_1RF0RA_0RD1LF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18126_06 : ~halts (TM_from_str "1RB0LB_0LC0LD_1RA1LC_1RC1RE_0RF---_0RA1RG_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_18126_07 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LD1RC_1RE0LB_0RG0RF_0RA---_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18126_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RA0LD_1LA0RG_0RF---_1RD0RB_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F D [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_18126_09 : ~halts (TM_from_str "1RB0LB_0LC0RF_0LA1RD_1RE0LB_1RF1RG_1LC---_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [0] [0] [1;0] [0] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1;1] [1;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18126_10 : ~halts (TM_from_str "1RB0LB_0LC0RF_0RD0RC_0LE0RF_1LA0RA_0RG---_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A F A [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18126_11 : ~halts (TM_from_str "1RB0LB_0LC1RD_1LA0LD_0RE0RG_1RF0RE_1LA0RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_18126_12 : ~halts (TM_from_str "1RB0LB_0LC1RD_1RE0LD_0RE0LF_1RA1RG_1RG0RF_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D E [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_18126_13 : ~halts (TM_from_str "1RB0LB_0LC1RD_1RE0LD_0RE1LF_1RA1RG_0LB0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D E [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18126_14 : ~halts (TM_from_str "1RB0LB_0RC0LB_1LD0LE_0LA1RF_0RF0RE_1RG---_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
