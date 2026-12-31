(* SBC7_18087.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18087) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18087_00 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD0RB_1RE0LG_1RF1RB_0LD---_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18087_01 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE---_0RA0RF_1RE0RG_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18087_02 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE---_0RA0RF_1RE1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18087_03 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE---_0RB0RF_1RE0RG_0LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18087_04 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE---_0RB0RF_1RE1RG_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18087_05 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1RC_1RE1RF_0RA0RD_0RG0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_18087_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD---_1LA0LE_0RF0RB_1RG0RF_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01111 d1=11111 d1a=11 *)
Lemma sbc7_18087_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LD1RA_0LA1LD_0RG1RF_0RB0RC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [1] [1;1;1] [1] [0;1;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18087_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_0RE1RD_1RF0RG_1LA0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18087_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1LA1RG_1RF---_1LA0RA_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18087_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0RD_0LB---_1LB1RF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18087_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0RD_0LB---_1RF1RG_0LC0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18087_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0RD_0LB---_1RF1RG_0LE0RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18087_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0RD_0LB---_1RF1RG_0RA0RE_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18087_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0RD_0LB0LC_1RB0RF_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
