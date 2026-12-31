(* SBC7_13107.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13107) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13107_00 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LB1RD_0RF1LE_---0LF_1LA0LD_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LG_1RB1LD_0LF1RE_---0RF_1RA0RD_0LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13107_01 : ~halts (TM_from_str "1RB0LA_1LC1LD_1RA0RB_0LC0RE_0RA1RF_1RG---_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13107_02 : ~halts (TM_from_str "1RB0LA_1LC1LF_1RA0LD_1RE0RB_1RB0LF_---0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13107_03 : ~halts (TM_from_str "1RB0LA_1LC1LF_1RA0LD_1RE0RB_1RB0LF_---0RG_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13107_04 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LD0LD_0RE0LA_0LF0RG_1RE1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13107_05 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_---0RB_0LA0RF_1RG0RD_0LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13107_06 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_---0RB_0LA0RF_1RG0RD_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13107_07 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA1RD_0LD0RB_1RG0RF_1LA0RD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13107_08 : ~halts (TM_from_str "1RB0LA_1RC1LF_0RD---_1LD1RE_0RA0LF_0LB1RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C E [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13107_09 : ~halts (TM_from_str "1RB0LA_1RC1RE_0LD1LC_1RA1LA_0RG0RF_---0RG_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13107_10 : ~halts (TM_from_str "1RB0LB_0LB1LC_0LD0LA_1LE0RF_1RD1LG_1RD1LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB1RC_0RD0RA_1RE0LF_1LD1RG_1LD1RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F C B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13107_11 : ~halts (TM_from_str "1RB0LB_0LC---_1RE0LD_1LC0LG_1RF0RF_1RG1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13107_12 : ~halts (TM_from_str "1RB0LB_0LC---_1RE0LD_1LC1RD_1RG0RF_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13107_13 : ~halts (TM_from_str "1RB0LB_0LC---_1RG1RD_0LE1RG_1RG1LF_1LD0RD_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC---_1LG1LD_0RE1LG_1LG1RF_1RD0LD_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F D C [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13107_14 : ~halts (TM_from_str "1RB0LB_0LC0LB_0RD1RD_0RE---_1LF1RG_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
