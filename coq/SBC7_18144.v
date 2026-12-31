(* SBC7_18144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18144_00 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LC_1RE1RA_1RB0RF_0RG---_1LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18144_01 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LC_1RE1RA_0RG0RF_0RB1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18144_02 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RE0LD_0RE1RG_0LF0RA_1LC1LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_18144_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RD0LC_1LE1RF_1LB0RD_1RG1RE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [1] [0] [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18144_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LD_0RE0RA_---0LB_0RG1LC_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18144_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RD1LD_1RE0RA_---0LF_0RG1LC_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18144_06 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0LF0RF_1RE1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18144_07 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE---_0RA0RF_1RE0RG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18144_08 : ~halts (TM_from_str "1RB0LC_1LC1RD_1LA1RC_1RE1RF_0RA0RD_0RG0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18144_09 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1RE_1RA1RE_1LA0RF_1RC1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18144_10 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LG_1LE1RA_0LF0RB_1RC0LA_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18144_11 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD0LC_1LE1RF_0LB0RB_1RG0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18144_12 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LF_1LE1RA_0LB---_0RA0RG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18144_13 : ~halts (TM_from_str "1RB0LC_1RC0LC_0RD1LF_0RE0RF_1LF1RB_0LG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D C [0] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18144_14 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LD0RF_1LB0RE_0RC1RG_1RD0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
