(* SBC7_18083.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18083) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18083_00 : ~halts (TM_from_str "1RB0LC_1LA1LD_0RD1RE_1LE1RD_0RF0RC_1RG0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18083_01 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LD---_1LE0LB_1RF0RB_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18083_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RD1RE_1LE1RD_0RF0RC_1RG0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18083_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LB_0RE1RG_1RF1LE_1LA0RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18083_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RE_1LC1RF_---1LD_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18083_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RF_1RE1RF_0RA0RD_0LG0LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18083_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RF_1RE1RG_0RA0RD_0LA0RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18083_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RF_1RE1RG_0RA0RD_0LA1RE_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18083_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RG_1RE---_0RA0RF_1RG0RG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18083_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1LB1RE_0RA0RF_1RC0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18083_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0RA0RF_1RG0RG_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18083_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RC_1RB0RE_1RG1RF_0RA0LG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18083_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RC_1RE1RG_1RF0RD_1LF0LA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18083_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RE_1RE0RF_0LD0RA_1LF1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18083_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RF_1RE1RG_0RA0RD_0LF1RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
