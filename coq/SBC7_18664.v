(* SBC7_18664.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18664) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18664_00 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD0LC_1LE1RF_0LA0RG_1RG0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18664_01 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD0RG_1LE1RA_0LA1RC_0RD1LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18664_02 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD0RG_1LE1RA_0LA1RC_0RD1LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18664_03 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD0RG_1LE1RA_0LA1RC_0RD1LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18664_04 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD1LE_1LE1RF_0LA0RA_1RG0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18664_05 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD1LE_1LE1RF_0LA0RG_1RG0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_18664_06 : ~halts (TM_from_str "1RB0LF_0LB1RC_1LD---_1LA1RE_0RG1RD_0LG1LA_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=101 d1a=1 *)
Lemma sbc7_18664_07 : ~halts (TM_from_str "1RB0LF_0LB1RC_1LD1RA_1LF1LE_1LC0LG_0RB0RF_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_1RD1LA_1RF1RE_1RC0RG_0LB0LF_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;0;1] [1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18664_08 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD---_1LE0RA_0RC0LF_1LA0LG_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18664_09 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1RE_0LC0RA_1LA1RG_1LA0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18664_10 : ~halts (TM_from_str "1RB0LF_0LC---_0LA0RD_0LE0RF_1RF1RB_0RG1LC_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18664_11 : ~halts (TM_from_str "1RB0LF_0LC---_0LD1LC_1RD1RE_0RA0RG_1LC1RE_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18664_12 : ~halts (TM_from_str "1RB0LF_0LC---_0LD1LC_1RD1RE_0RA0RG_1RB1RE_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18664_13 : ~halts (TM_from_str "1RB0LF_0LC---_0LD1LC_1RE1RG_1RF0RD_1LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18664_14 : ~halts (TM_from_str "1RB0LF_0LC---_0LD1LC_1RE1RG_1RF0RF_1LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
