(* SBC7_16780.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16780) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16780_00 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RF0LD_0RE0LD_1LF1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16780_01 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RF0LD_1RA1LG_0RF---_1RD1RD_0LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16780_02 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1RB_0RF0RG_1LE1RB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16780_03 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1RB_0RF0RG_1LE1RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16780_04 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1RB_0RF0RG_1RB0LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16780_05 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1RB_0RF1RG_1LE1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16780_06 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1RB_0RF1RG_1LE1RB_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_16780_07 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1RB_0RF1RG_1RB0LD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16780_08 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1RB_0RF1RG_1RB0LD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_16780_09 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0LB1RB_1RF0RG_1LG1LG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_16780_10 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0RE0LF_0RC0LB_1LD0LG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [0] [1] [1;0;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16780_11 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LC1LB_0RC0RF_0LG---_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16780_12 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LC1LB_0RC0RF_0LG---_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16780_13 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_1LC1LB_0RF0LD_0LG---_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16780_14 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RB0LD_1LC0LB_1RF1RC_0LA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
