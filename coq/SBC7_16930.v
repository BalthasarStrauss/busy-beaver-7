(* SBC7_16930.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16930) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16930_00 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LA1LD_0RE0LA_0RG0RB_1RG---_1LD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16930_01 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LD1RC_1RA0LC_1RB---_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16930_02 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LF1LD_1LE0RA_1RD0LC_0RD0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16930_03 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LC_1RG0LE_0RA0RF_1LB0RD_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16930_04 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LB_1LD---_0RG0LA_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16930_05 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LB_1LD---_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16930_06 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LB_1LD---_0RG0LC_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16930_07 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LB_1LD---_0RG0LE_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16930_08 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LB_1LD---_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16930_09 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LB_1LF---_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16930_10 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LB_1LF---_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16930_11 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LF_1LD---_0RG0LA_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16930_12 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LF_1LD---_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16930_13 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LF_1LD---_0RG0LC_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16930_14 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RD1LD_0RA0LF_1LD---_0RG0LE_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
