(* SBC7_19615.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19615) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19615_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0RF_1LE1RG_1RC0LA_1LD1RA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19615_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0RG_1LE1RE_0RF0LA_---1LB_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19615_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0RG_1LE1RE_1RF0LA_---0RG_1LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_19615_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0RG_1LE1RF_0LF0LA_1RA0LA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B C [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19615_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RD_0LE0RA_1LA1RF_0RG---_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19615_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RE_1LE0LF_0RD0RG_1LA---_1RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19615_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RF_1LC0LE_1LA---_0RD0RG_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19615_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_0LE0LF_1LA1RC_0RG---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19615_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_0LE0LF_1LA1RC_0RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19615_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_0LE0RF_1LA1RC_---1LG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19615_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_0LE0RF_1LA1RC_---1LG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19615_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_0LE1LF_1LA1RC_0RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19615_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_0LE1LF_1LA1RC_0RG---_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19615_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_0LE1RF_1LA1RC_---1LG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19615_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RG_0LE1RF_1LA1RC_---1LG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
