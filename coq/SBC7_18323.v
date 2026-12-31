(* SBC7_18323.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18323) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18323_00 : ~halts (TM_from_str "1RB0LB_1LC0LB_1RD1LA_1RE0RD_1RF1RG_1LA0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18323_01 : ~halts (TM_from_str "1RB0LB_1LC0LB_1RD1LA_1RE0RD_1RF1RG_1LB0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18323_02 : ~halts (TM_from_str "1RB0LB_1LC0LB_1RD1LA_1RE0RD_1RF1RG_1LC0RC_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18323_03 : ~halts (TM_from_str "1RB0LB_1LC0LB_1RD1LA_1RE0RD_1RF1RG_1LC1LE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18323_04 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LA0LB_0RE1RD_0RA0RF_1RE1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B E [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18323_05 : ~halts (TM_from_str "1RB0LB_1LC0LD_1RD0LB_0LA0RE_1RF1RC_0RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18323_06 : ~halts (TM_from_str "1RB0LB_1LC0LD_1RD0LB_0LA0RE_1RF1RG_0RD0RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_18323_07 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RF0LD_1LA---_1LA1RC_1RG1RF_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_18323_08 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RF0LD_1LA0RB_1LG1RC_1RD1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_18323_09 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RF1LD_0RB---_1LA1RC_1RG1RF_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18323_10 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LA0LD_1LC---_0RF1RE_0RA0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_18323_11 : ~halts (TM_from_str "1RB0LB_1LC0LE_1LF0LD_1LA0RC_1LA1RF_0RG---_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18323_12 : ~halts (TM_from_str "1RB0LB_1LC0LF_1RF1RD_0LA1RE_1LD1RC_0RE0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18323_13 : ~halts (TM_from_str "1RB0LB_1LC0LG_0LD0LB_1RE---_0RE1RF_1RG0RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_18323_14 : ~halts (TM_from_str "1RB0LB_1LC0LG_1LD0LB_1RE---_1RG0RF_1RB1RE_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [1] [1;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.
