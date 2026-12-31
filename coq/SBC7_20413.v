(* SBC7_20413.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20413) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20413_00 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0RE1RF_0LE1LB_---1LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20413_01 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_1RE1RF_0LB1LB_---0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20413_02 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_1RE1RF_0LB1LB_---0RA_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20413_03 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_1RE1RF_0LB1LB_---1LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20413_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_1RE1RF_1LB1LB_---0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20413_05 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_1RE1RF_1LB1LB_---0RA_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20413_06 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_1RE1RF_1LB1LB_---1LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_20413_07 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RC_1LB1RF_0LA1LB_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20413_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1RD_0RE0RA_1LF0RC_0LB1LE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [1;1;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_20413_09 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0RA_0LE---_1LB0LF_0LC1LE_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C A [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20413_10 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0RB_1LE0RA_0LB---_1LG0LD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20413_11 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20413_12 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20413_13 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE0LF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20413_14 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0RB_1LE0RA_0LB0RC_1LE0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.
