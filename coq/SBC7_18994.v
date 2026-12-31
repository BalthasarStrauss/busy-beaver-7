(* SBC7_18994.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18994) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18994_00 : ~halts (TM_from_str "1RB0RE_0LC1RF_0LD1LD_1RA0LF_0RB1RA_0RC0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C B [0] [0] [1;0] [0] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18994_01 : ~halts (TM_from_str "1RB0RE_0LC1RF_0LD1RC_1LE1RD_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18994_02 : ~halts (TM_from_str "1RB0RE_0LC1RF_0RA1LD_0LE0RB_1LA1LB_1RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_18994_03 : ~halts (TM_from_str "1RB0RE_0LC1RF_0RA1LD_0LE0RB_1LA1LB_1RD1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=101110 d1=101101 d1a=1 *)
Lemma sbc7_18994_04 : ~halts (TM_from_str "1RB0RE_0LC1RF_0RA1LD_0LE1LF_1LF0LC_1RG---_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [0] [0;1;0] [0] [1;0;1;1;1;0] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18994_05 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD0LD_1RE0LD_0RB1LA_0RG---_1LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18994_06 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RA0LB_0RA1LG_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18994_07 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RC_1RE0LD_0RB1LA_0RG---_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=- *)
Lemma sbc7_18994_08 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1RD_1LA0LG_---0RF_1RC1RA_0LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18994_09 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE0RD_1LB0LA_0LF0RD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18994_10 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1LD_0RE0LC_0LF1RC_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18994_11 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1RD_1LD0LC_0LF1RD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18994_12 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LE1RD_1LE1RC_0LF0LD_0RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18994_13 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RA0LD_1LC1RD_1LA---_0RC0RG_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_18994_14 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RE0RD_0RB0LE_1LD1LB_1RG0RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [0] [1;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.
