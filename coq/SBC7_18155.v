(* SBC7_18155.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18155) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_18155_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0LG_1LE0RA_1LF0LC_0LB0LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18155_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE0LC_1LA0LA_1RG0RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18155_02 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RE_1LA0LC_1RF0RG_1RC1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18155_03 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_0LG1LE_0RF1LE_1RB0LC_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_18155_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1LE0LC_0LC0RB_1RB1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18155_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RF_1LG0LE_0RF---_1LG0RA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18155_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RF_1LG1LE_0RC---_1LG0RA_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18155_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RF_1RD1RE_1LF---_0RG0LC_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F B [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18155_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1LF0LE_0RD---_0RC0LC_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18155_09 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1RD1RE_1LF---_1RB0LC_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18155_10 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA1RG_1RD1RE_1LF---_1RE0LC_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18155_11 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0RE_1LA0LD_1RF0RG_1RC1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18155_12 : ~halts (TM_from_str "1RB0LD_1RC0RC_0LA0RE_1LA1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18155_13 : ~halts (TM_from_str "1RB0LD_1RC0RC_0LA1LE_1LA1RD_---1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_18155_14 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LB1RG_0LF1RE_1LA1RB_0LE1LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.
