(* SBC7_18095.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18095) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18095_00 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LD0RA_1RE0LF_0RB0LE_1RG0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18095_01 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RD0RA_1LE0RA_0LB0LG_0RC---_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B D [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18095_02 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RD0RA_1LE0RA_0LB0LG_1LB0RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B D [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18095_03 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RD0RA_1LE0RA_0LB1LG_0RC0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18095_04 : ~halts (TM_from_str "1RB0LD_1LC1RF_1RD0RA_1LE1LF_0LB0LG_0RC1RC_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F A [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18095_05 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RA0LB_1LE0RE_1RF0LC_0RA0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=011 *)
Lemma sbc7_18095_06 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LF1RA_1RF1LE_0LB0RD_0RA0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18095_07 : ~halts (TM_from_str "1RB0LD_1RC---_0LA1RF_0LE1LD_1RE1RF_1RA0RG_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18095_08 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RF_0LE1RC_1RE1RC_1RD1RG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=00111 d1=00110 d1a=- *)
Lemma sbc7_18095_09 : ~halts (TM_from_str "1RB0LD_1RC---_1RD1RD_1LE0RF_1LG0LA_1RC0RA_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [1] [0] [1] [0;0;1;1;1] [0;0;1;1;0] [0;0;1;1;1] (@nil Sym) [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18095_10 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LA1RE_1LB1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18095_11 : ~halts (TM_from_str "1RB0LD_1RC0LD_0LB1RE_1LB1RD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_18095_12 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA0RF_1LC1RC_1RG1RA_0RA0RB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18095_13 : ~halts (TM_from_str "1RB0LD_1RC0LE_1RD0LG_1LB0RG_0LF1RF_1LB---_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18095_14 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LA0RG_1LC1RE_0RF---_0RB0RF_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [1] [1;0;0] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.
