(* SBC7_17106.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17106) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17106_00 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17106_01 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_1LB1LG_0RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17106_02 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17106_03 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_0LF---_1RG0LF_0LG1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17106_04 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_0RC1LE_1LF---_0RG1RG_1LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17106_05 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LB0RA_1LF1LE_0LF---_0RG0LF_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17106_06 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RA_0RC1LA_1RC0LF_1LE1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_17106_07 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RA_1RC0LA_0LF0RG_1LA1LF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17106_08 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RF_0LA1LA_1RD0LF_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17106_09 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD0RF_0LA1LA_1RE0LF_1RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17106_10 : ~halts (TM_from_str "1RB1RE_1RC0RD_1LD1RG_0LG0LE_1LD1RF_0LA---_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17106_11 : ~halts (TM_from_str "1RB1RE_1RC0RE_0LD---_1LE0RE_0RF0LE_1LC1RG_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17106_12 : ~halts (TM_from_str "1RB1RE_1RC0RE_0LD---_1RA1LD_0RF0LF_1LG0LD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17106_13 : ~halts (TM_from_str "1RB1RE_1RC0RE_0LD---_1RA1LD_0RF0LF_1LG0LD_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17106_14 : ~halts (TM_from_str "1RB1RE_1RC0RE_0LD1RE_1RF0LC_1LD0RG_1RA0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
