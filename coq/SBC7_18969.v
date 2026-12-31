(* SBC7_18969.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18969) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18969_00 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RD0LB_0LE1RE_1RF0RA_1LG1LD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18969_01 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RD0LB_0RA1RE_0LE0LF_0LG---_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18969_02 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RD0LB_0RA1RE_0LE0LF_1LG---_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18969_03 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RD0LB_0RA1RE_0LE0LF_1LG---_1RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18969_04 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RD0LB_0RA1RE_0LF---_0LG0LF_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18969_05 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RD0LB_0RA1RE_0LF---_1LG0LF_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18969_06 : ~halts (TM_from_str "1RB0RD_1LC1RC_0RD0LB_0RA1RE_0LF---_1LG0LF_1RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18969_07 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LD0RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18969_08 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LD1RA_1RE0LE_0RB0LF_0RB0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18969_09 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LD1RA_1RE0LF_0RB1RF_0RB0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18969_10 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LD1RA_1RE1LF_0RB0RF_0LD0RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18969_11 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LF0LD_0RE1LC_1RC1RG_1RD1LC_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18969_12 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_0RE0RA_0RF0LF_0RG1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_18969_13 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_0RE0RA_0RF1RG_1LC1RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=011101 d1=001001 d1a=- *)
Lemma sbc7_18969_14 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LE1LD_0RE0LF_1RF1RC_0LC0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F B [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.
