(* SBC7_16889.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16889) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16889_00 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0RF_0RF1RE_1LB0LD_1RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16889_01 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0RF_0RF1RE_1LB0LD_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16889_02 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0RF_0RG1RE_1LB0LD_0LD---_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16889_03 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0RF_0RG1RE_1LB0LD_0LD---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16889_04 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0RF_0RG1RE_1LB0LD_1RA---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16889_05 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0RG_0RB1LD_0LF---_1RA0LD_1LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16889_06 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA1RF_0RG1RE_1LB0LD_0LG---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16889_07 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LD0RD_0RF0LE_0LC0LD_1RA0RG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16889_08 : ~halts (TM_from_str "1RB1RD_1RC0LE_1RD---_1LB0RF_0LA1RD_1RD1RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16889_09 : ~halts (TM_from_str "1RB1RD_1RC0LE_1RD---_1LB0RF_0LA1RE_1RD1RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16889_10 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD---_1RG1LE_0LD0LF_0RA1LE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16889_11 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD---_1RG1LE_0LD0LF_0RA1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16889_12 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD---_1RG1LE_0LD0LF_0RA1RE_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16889_13 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD---_1RG1LE_0RF0LF_0RA1LC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16889_14 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD0LE_0RG1LC_0RA---_1RE1LC_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
