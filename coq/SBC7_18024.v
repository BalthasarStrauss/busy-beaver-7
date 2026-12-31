(* SBC7_18024.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18024) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18024_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RA_1LA1RC_1RB0RF_1RD0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18024_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_1LC0LE_0RB0LF_0LG0RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18024_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RF_1LC1RC_---1RB_0RA0RG_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18024_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LA0RG_1LF0LE_0RB0LG_1LA---_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18024_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LC0LA_1LA1RD_1RF1RG_1RC0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18024_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_1LC0RA_1LA1RD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18024_06 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1LE_1LF0LE_0RA1LA_0RE1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_18024_07 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD0RC_0LE0LF_1LF1LA_0RB0LG_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18024_08 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1LE_1LF0LE_0RA1LA_0RE---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_18024_09 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA1RE_1LE1RD_0RB0RF_0LD0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18024_10 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_0LE0RF_1LA1RE_1RD1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18024_11 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LA0RF_1LA1RD_1RD1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100111 d1=111111 d1a=11 *)
Lemma sbc7_18024_12 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1RA_1RE0RG_1LA0LF_1LD1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18024_13 : ~halts (TM_from_str "1RB0LE_0LC---_1LE1RD_0RC0RG_1RF1LE_1RC1LA_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18024_14 : ~halts (TM_from_str "1RB0LE_0LC---_1LF0LD_0RE1RG_1LC0RF_1RG1RC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
