(* SBC7_18145.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18145) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_18145_00 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD1RG_1LB1LA_0RB1LF_1RF0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [0] [0;0] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18145_01 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD1RF_0LA1LE_1LA0RA_1RE---_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18145_02 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1RG_1RB0LE_1RE1RF_1LA---_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G B [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18145_03 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD1RF_0LF1LE_0RA0LC_0RB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_18145_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RD_0RB1RE_0LA1LF_---0LG_0LC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18145_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LG_0LE---_0RG1LF_1RG1LB_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18145_06 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF0RG_0RB1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18145_07 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD0LC_1RE1RC_1LF0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18145_08 : ~halts (TM_from_str "1RB0LC_1RC1LD_1RD0RA_0LE0RF_1RF1LE_0LG0RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18145_09 : ~halts (TM_from_str "1RB0LC_1RC1LD_1RD0RA_0LE0RF_1RF1LE_0RG0RB_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18145_10 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RF_0LA1LE_---0RC_1RG1LA_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18145_11 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1RF_0LA1LE_---0RA_1RG0RC_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=8 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_18145_12 : ~halts (TM_from_str "1RB0LC_1RC1RA_0LD0LF_1RE1LA_0RA0RG_---1LE_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 8%nat A E A [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=8 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_18145_13 : ~halts (TM_from_str "1RB0LC_1RC1RA_0LD1LF_1RE1LA_0RA0RE_---0LG_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 8%nat A E A [1] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18145_14 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD0RB_1RE0LG_0RF0LB_1LC---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
