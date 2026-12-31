(* SBC7_18101.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18101) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18101_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LF_1LA1RC_1RF---_0RB0RG_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18101_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0LF_1LA1RC_1RF1LG_0RB0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18101_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RA_1LA1RC_1RB0RF_0RC1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18101_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RA_1LA1RD_1RB0RF_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18101_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_1LA1RD_1RC---_1RC1RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18101_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_1LC1RC_---1RF_1RC0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18101_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_1LF0RE_0LF---_0LC0RB_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18101_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_0LC0LE_0RB0LF_0LG0RE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B E [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_18101_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_1LF1LA_1RC---_0RB1RG_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18101_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LC0LA_1LA1RD_1RF0RG_1RC0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18101_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LC0RA_1LA1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18101_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA---_1LA1RE_1LA1RG_1RG0RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18101_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LD1RF_1LE1RD_0RD0LA_1RG---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18101_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA1LE_0RA1RG_1RE---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18101_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RA_1LA1LE_0RA1RG_1RE---_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
