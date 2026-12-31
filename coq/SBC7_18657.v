(* SBC7_18657.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18657) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18657_00 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD1RF_1RC0LE_1LB1LA_0RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18657_01 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD1RG_0RE0LD_1LF1RA_0LC0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18657_02 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD---_1LA1RF_0LA1RD_0RA0RG_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18657_03 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD---_0LG0RE_1RF0RC_1RD0LD_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18657_04 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD0RE_1LA1RD_0RF0LC_1RG---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18657_05 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD0RE_1LA1RD_0RF0LD_0LA1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18657_06 : ~halts (TM_from_str "1RB0LE_1RC1RE_0LD0RE_1LA1RD_1RG0RF_0LC---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_18657_07 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RB_0LE0RA_1LF1LG_1RA0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [1] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_18657_08 : ~halts (TM_from_str "1RB0LE_1RC1RE_0RD0RB_1RE1RA_1LA0LF_1LG0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [0] [1] [0;1;0] [1] [1;0;1;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18657_09 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD0RG_0LF0LA_1LD---_1RF0RC_1RB1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18657_10 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD---_1LA0RE_0RG0LF_1LA1RD_0LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18657_11 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD---_1LA0RE_0RG0LF_1LA1RF_0LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_18657_12 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RB_0LB0RA_1LF0RE_0LA0LG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011011 d1=001011 d1a=- *)
Lemma sbc7_18657_13 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RB_1LC0RA_1LA0LF_1LG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B C [0] [1] [0;1;0] [1] [0;1;1;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_18657_14 : ~halts (TM_from_str "1RB0LE_1RC1RE_1RD0RB_1LC1RA_1LA0LF_0LD1LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1] [1;1;1;1] 15000%N. Qed.
