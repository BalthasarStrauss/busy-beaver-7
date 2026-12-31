(* SBC7_13332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13332_00 : ~halts (TM_from_str "1RB0LB_1LC1LE_0LD1LC_1RA1RF_---1RD_0RA0RG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13332_01 : ~halts (TM_from_str "1RB0LB_1LC1LE_0LD1LC_1RA1RF_---1RD_0RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13332_02 : ~halts (TM_from_str "1RB0LB_1LC1LE_0LE1LD_0LB0LG_0LF0RE_1RA0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_0RE1RD_0RB0RG_0RF0LE_1LA0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13332_03 : ~halts (TM_from_str "1RB0LB_1LC1LE_0LG0LD_1RA0RE_1LG1RF_---0RD_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_13332_04 : ~halts (TM_from_str "1RB0LB_1LC1LE_1LE0RD_0LF0RC_0LD1RA_1LG1LB_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RE_1RE0LD_0RF0LC_0RD1LA_1RG1RB_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D C [0] [0] [0;1;0] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13332_05 : ~halts (TM_from_str "1RB0LB_1LC1LF_---0LD_0RE1LE_0LF0RA_1RA1RG_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13332_06 : ~halts (TM_from_str "1RB0LB_1LC1LF_---0LD_0RE1LE_0LF0RA_1RA1RG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13332_07 : ~halts (TM_from_str "1RB0LB_1LC1LF_---0LD_0RE1LE_0LF0RA_1RA1RG_1LG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13332_08 : ~halts (TM_from_str "1RB0LB_1LC1LF_0LD1LC_1RD1RE_0RA0RF_1LA0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13332_09 : ~halts (TM_from_str "1RB0LB_1LC1LF_0LD1LC_1RE1RG_0RB---_1RD0RD_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13332_10 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LD0LB_1LE---_1RA0LG_0LE0RF_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_1RD0RB_1RE---_1LA0RG_0RE0LF_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13332_11 : ~halts (TM_from_str "1RB0LB_1LC1LF_1LG0RD_1LE1RD_1LB1RC_0LB0LA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_1RG0LD_1RE1LD_1RB1LC_0RB0RA_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13332_12 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RA1LD_1LE1RF_0LC0LG_0RD0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_1LA1RD_1RE1LF_0RC0RG_0LD0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13332_13 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RD0RC_1LE1RC_1LB0LB_---0LG_1LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_1LD0LC_1RE1LC_1RB0RB_---0RG_1RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D B G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13332_14 : ~halts (TM_from_str "1RB0LB_1LC1LG_0LA1LD_1RC0LE_0RF---_1RA0LD_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RG_0RA1RD_1LC0RE_0LF---_1LA0RD_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B F B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
