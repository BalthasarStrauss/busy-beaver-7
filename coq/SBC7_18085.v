(* SBC7_18085.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18085) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18085_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0LB1LG_1LF0RA_0RE0RC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18085_01 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LF_0RE0RF_1LF0RG_0LG0RA_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_18085_02 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RB_0RE0RA_1LF0LE_0LG0LD_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [0;0;1] [1] [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=110011 d1=010011 d1a=- *)
Lemma sbc7_18085_03 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RB_1RE0RA_1LE0LF_0LA0LG_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [0;0;1] [1] [1;1;0;0;1;1] [0;1;0;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18085_04 : ~halts (TM_from_str "1RB0LC_1RC---_1RD1LF_1RE0RG_1RF1LE_1LA1RD_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18085_05 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD0LC_1LE1RF_0LB0RB_1RG1RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18085_06 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD0LC_1LE1RF_0LB0RG_1RG0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18085_07 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LF_1LE1RA_0LB0LC_0RE0RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18085_08 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LF_1LE1RA_0LB0RG_0RA0RE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18085_09 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LF_1LE1RA_0LB1RG_0RE0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18085_10 : ~halts (TM_from_str "1RB0LC_1RC0LC_0RD1LF_0RE0RF_1LF1RB_0LG0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18085_11 : ~halts (TM_from_str "1RB0LC_1RC0LD_0RD1RF_0RE0LA_1RF0RG_1LB0LF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18085_12 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD1RF_0LA1LE_1LA0RA_1RE0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18085_13 : ~halts (TM_from_str "1RB0LC_1RC0RA_0RD0LF_0RE---_1LB1RB_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18085_14 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1RG_1RB0LE_1RE1RF_1LA---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
