(* SBC7_18740.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18740) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18740_00 : ~halts (TM_from_str "1RB0LF_1RC1RB_1RD0LD_0LE0RF_1LA1RE_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18740_01 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0LE_1RE1RG_1LA0RC_0RC1LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18740_02 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD0RG_0RE0RC_1RF0LF_1LA1RF_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18740_03 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RG_0RE0RC_1RF0LF_1LA1LF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18740_04 : ~halts (TM_from_str "1RB0LF_1RC1RC_1RD1RG_0RE0RC_1RF0LF_1LA1RF_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18740_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_1RG0RE_0LF1RG_1LA1RF_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18740_06 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_1RG1RE_0LA0LG_1LA1RF_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18740_07 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_1RG1RE_0LA0LG_1LA1RF_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18740_08 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_1RG1RE_0LA0RG_1LA1LF_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18740_09 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RG_0RE0LD_1LF1RA_0LC0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18740_10 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LD0RG_0RE0LD_1LF1RA_0LC1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_18740_11 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD---_0LE1LD_1RF0LA_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18740_12 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD---_1LA0RE_1RD1RG_0RC1RD_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_18740_13 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD0RB_1LE0RA_0LA---_1LG0LD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_18740_14 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD1RC_1LE1RB_0LA---_0LG0LC_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.
