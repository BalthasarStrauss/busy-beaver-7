(* SBC7_4239.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4239) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_4239_00 : ~halts (TM_from_str "1RB0LF_1RC1RC_1LD0RD_0RF0LE_0LC0LE_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_4239_01 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0LG_1RE1RG_0LF---_0RB1LA_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4239_02 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0RF_1LE0RB_0LG0LF_0RA0LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_4239_03 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0RG_0LE---_1RA1LE_1RG0LE_1LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_4239_04 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0RG_1RE---_1LA0RC_1LE1RE_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4239_05 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1LC_1LE1RG_0LB0LA_---1RD_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_4239_06 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RF_0LE---_1RA1LE_0RB0RG_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4239_07 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RF_0LE---_1RA1LE_0RB0RG_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4239_08 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RG_0LE0RB_1RA1LE_---0LE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_4239_09 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RG_1LE0RB_0LD0LA_0LC0RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_4239_10 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RG_1LE0RB_0LD0LA_0LC1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_4239_11 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RG_1LE0RB_1LC0LA_1LE1RD_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111101 d1=111111 d1a=111 *)
Lemma sbc7_4239_12 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RG_1LE0RB_1LC0LA_1LE1RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_4239_13 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RG_1RE1LB_1LA---_1LC1LA_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_4239_14 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RG_1RE1RG_1LA---_1LC1LA_0RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
