(* SBC7_18629.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18629) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18629_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_1RF1RE_1LA1RC_0RA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18629_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RA1LA_1RF1RE_1LA1RF_0RA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18629_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RB1LD_0RA0RG_1LF---_1LA0LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18629_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RG0LD_1RA1LE_0RF1RG_---0LB_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18629_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RG1LD_0RA0RG_1LF---_1LA0LE_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18629_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF1LD_0RA---_0LB0RG_1RG1RA_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18629_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RA0LD_1RA1LE_0RF1RG_---0LB_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18629_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RA0LD_1RE1LF_1RB0RE_0RF0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18629_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RA0LD_1RE1LF_1RB0RG_0RF0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18629_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RC1LD_0RA0RG_1LF---_1LA0LE_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18629_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD0LD_1RE0LA_0RF1LG_1LC1RD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18629_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RE1LD_0RA0RE_0RF0LG_0LB0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18629_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RA0LD_0LB1RB_0RA1RF_1RC0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18629_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RA0LD_0LB1RB_0RA1RF_1RC0RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18629_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RA0LD_0LB1RB_0RA1RF_1RG0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.
