(* SBC7_18239.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18239) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18239_00 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LF0RB_---0RF_1RG0RD_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18239_01 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LG0RB_---0RF_1RG0RD_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18239_02 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0RB0RB_---0RF_1RG0RD_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18239_03 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_1LF0RB_---0RF_1RG0RD_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18239_04 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_1LG0RB_---0RF_1RG0RD_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18239_05 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_1RA0RB_---0RF_1RG0RD_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18239_06 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_1RA0RB_---0RF_1RG0RD_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18239_07 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_1RA0RB_---0RF_1RG0RD_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [0] [0] [1;1] [0] [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18239_08 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_1RB0RB_---0RF_1RG0RD_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18239_09 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LE0RD_0RB1LC_1RD0LD_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18239_10 : ~halts (TM_from_str "1RB0LA_1RC---_0LD0LG_0RE1LD_0RG0LF_0LG0RB_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18239_11 : ~halts (TM_from_str "1RB0LA_1RC---_0LD0RG_0RE1LD_0RG0LF_0LG0RB_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G C [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=111010 d1=110110 d1a=- *)
Lemma sbc7_18239_12 : ~halts (TM_from_str "1RB0LA_1RC0RA_0RD0LD_1LE0LF_1LC---_0RA1LG_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D B [0] [0] [1;1;0] [0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18239_13 : ~halts (TM_from_str "1RB0LA_1RC1LF_1RD0RC_1LE0RB_0RA0LB_0RF0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_18239_14 : ~halts (TM_from_str "1RB0LA_1RC1LF_1RD0RG_1LE0RB_0RA0LB_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.
