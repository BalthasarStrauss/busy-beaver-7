(* SBC7_18075.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18075) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18075_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1RA0RC_1RF1RB_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18075_01 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LA0LD_1RA1RG_1RF1RB_0RB0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18075_02 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC1LD_0RA1RE_0LB0RA_0RE0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18075_03 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC1LD_0RA1RE_0LB0RA_0RE1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18075_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC1LD_0RA1RE_1LD0RA_0RE0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18075_05 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RC1LD_0RA1RE_1LD0RA_0RE1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18075_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD0LB_1RF1RE_1RF0LF_0RA0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18075_07 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LE1LD_0RA0LB_0RF0RG_0LD0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18075_08 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_0LB1LE_0RA0RF_1RG---_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18075_09 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD1LD_1RC0LB_0RA0RF_1RG---_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18075_10 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE1LD_0LB1LG_1RB0RE_0RA0RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18075_11 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LB0RC_1RF0RE_0RD1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18075_12 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LD---_1RE0RE_1RF1LF_1LB0RD_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18075_13 : ~halts (TM_from_str "1RB0LB_1RC0RB_0RD1RE_1LE0LF_0RD0RA_1LG---_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18075_14 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD---_1RF0LE_1LD1RE_1RG1RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
