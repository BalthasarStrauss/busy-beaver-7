(* SBC7_19385.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19385) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_19385_00 : ~halts (TM_from_str "1RB1LB_1RC1RB_1RD1RG_1RE1LF_0LF---_1LA1LC_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19385_01 : ~halts (TM_from_str "1RB1LB_1RC1RC_0RD0LF_1RE0RA_1LC1RA_1LD0LG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19385_02 : ~halts (TM_from_str "1RB1LB_1RC1RC_1LD0RF_1RA0LE_0LD1RC_1RG0RB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19385_03 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LB0RG_1RE0LF_1LA0RB_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_19385_04 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LB1RG_0RC1LE_---0LF_0LA1LF_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B C [0] [0] [1;0] [0] [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19385_05 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LD0RD_0RG0LE_---1LF_0LC1LD_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19385_06 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LD1RF_0LA0LE_---1LD_1RG1RD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_19385_07 : ~halts (TM_from_str "1RB1LB_1RC1RE_0RD0RG_1LE1RB_0LA0LF_1RG1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19385_08 : ~halts (TM_from_str "1RB1LB_1RC1RE_1RD---_1LB1RF_0LA1LF_0RG0LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19385_09 : ~halts (TM_from_str "1RB1LB_1RC1RE_1RD0RG_1LB1RF_0LA1LF_0RC0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19385_10 : ~halts (TM_from_str "1RB1LB_1RC1RE_1RD0RG_1LB1RF_0LA1LF_0RC0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19385_11 : ~halts (TM_from_str "1RB1LB_1RC1RF_1RD---_1LE1RE_0RG0LF_0LA1LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19385_12 : ~halts (TM_from_str "1RB1LB_1RC1RF_1RD0RG_1LE1RE_0RC0LF_0LA1LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19385_13 : ~halts (TM_from_str "1RB1LB_1RC1RF_1RD0RG_1LE1RE_0RC0LF_0LA1LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19385_14 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD0RD_0LF0LE_1LD0LC_0RA0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
