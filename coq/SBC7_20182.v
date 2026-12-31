(* SBC7_20182.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20182) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_20182_00 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA0RG_1RC1LE_---0LF_0LD1LG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_20182_01 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA0RG_1RC1LE_---0LF_0LD1LG_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G G B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1 *)
Lemma sbc7_20182_02 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA0RG_1RG1LE_---0LF_0LD1LG_1LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1 *)
Lemma sbc7_20182_03 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA0RG_1RG1LE_---0LF_0LD1LG_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [1;1;0;0] [1;1;0;1] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20182_04 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA1RE_0LB0LE_0RA1LF_0LC0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C B [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20182_05 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA1RG_---1LE_---1LF_1RA0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20182_06 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA1RG_---1LE_1RB1LF_1RA0LC_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20182_07 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA1RG_1RB1LE_---1LF_1RA0LC_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20182_08 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1RG_0RF1LE_0LC0LC_---1LA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20182_09 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1RG_0RF1LE_1RF0LC_---1LA_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20182_10 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1RG_0RF1LE_1RF0LC_---1LA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20182_11 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD1RG_1RF1LE_0LC0LC_---0RB_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20182_12 : ~halts (TM_from_str "1RB1RD_1RC0RB_1RD0RG_1LA1RE_0LF---_0RG1LF_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20182_13 : ~halts (TM_from_str "1RB1RD_1RC0RB_1RD1RG_1LA1RE_0LF---_0RG1LF_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20182_14 : ~halts (TM_from_str "1RB1RD_1RC0RC_0LA1RD_0RE0RB_1RF0LE_0LG---_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
