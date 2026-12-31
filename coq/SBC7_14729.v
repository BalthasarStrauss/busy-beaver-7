(* SBC7_14729.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14729) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14729_00 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LF1RD_0LE---_0RG1RC_1RF0LB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14729_01 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LF1RD_0LE---_0RG1RC_1RG0LB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14729_02 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD0LB_0RE1RB_1LC1RF_0RG0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14729_03 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD0LB_0RE1RB_1LC1RF_0RG0RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14729_04 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD0LB_0RE1RF_1LC---_0RA1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B F A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_14729_05 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD0LB_1RA0RG_1LC1RF_0RC0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E A [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14729_06 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD0LB_1RA1RB_1LC1RF_0RG0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14729_07 : ~halts (TM_from_str "1RB0RD_0LC1RE_1RD0LB_1RA1RB_1LC1RF_0RG0RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14729_08 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LD1LC_1RE1RF_1RB---_0RG0RA_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14729_09 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LD1LC_1RE1RF_1RB---_0RG0RA_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14729_10 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LD1LC_1RE1RF_1RB---_0RG0RA_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14729_11 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LD1LC_1RE1RF_1RB---_0RG0RA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14729_12 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LD1LC_1RE1RF_1RB---_1RG0RA_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14729_13 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LE0RD_1LB---_1RD0LC_0RA0RG_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14729_14 : ~halts (TM_from_str "1RB0RD_0LC1RF_0RA1LD_0LE0RB_1LB---_1RG0RE_1LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
