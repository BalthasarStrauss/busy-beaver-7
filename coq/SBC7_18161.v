(* SBC7_18161.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18161) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1100 d1a=1 *)
Lemma sbc7_18161_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RE_0RD0LE_0RF1LG_1LG1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E A [1] [1] [0;1] [1] [1;1;0;1] [1;1;0;0] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_18161_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RE_1LB0LE_0RF1LG_1LG1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [0] [1] [0;1] [1] [0;1;1;1] [0;0;1;1] [0;1;0;1] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18161_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_1LA1RC_1RC---_1RC1RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18161_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_1LC0LE_0RB0LF_1LG0RE_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18161_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_0LC0LE_0RB0LF_1LG0RE_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B E [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18161_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_0LC0LE_0RB0LF_1LG0RE_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B E [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18161_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA1RF_0LG1LA_1LC---_0RG0LG_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18161_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LC1RD_1RG1LA_1RF0LF_0RB0LB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18161_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0RC_1LB1RG_---1LF_1LA0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D C [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18161_09 : ~halts (TM_from_str "1RB0LD_1RC1RF_0LA---_1LA1RE_1LA0LG_1RG1RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18161_10 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA0RG_0LC0RE_0LB0LG_1RB---_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18161_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RG_0LC0LE_0RB---_0RB0LG_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18161_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RF_0RE1LE_0LC1RA_0RG---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=010 d1a=- *)
Lemma sbc7_18161_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1RG_1LE0RB_1LA0LA_---0RA_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18161_14 : ~halts (TM_from_str "1RB0LD_1RC1RG_0LD---_0LB1LE_1LF0LC_1RB0RD_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
