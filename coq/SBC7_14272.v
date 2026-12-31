(* SBC7_14272.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14272) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14272_00 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1LA_0RE0RC_1LB1RF_1RG0LG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14272_01 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1LA_1LE1RF_1RC1RA_0RG1LE_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14272_02 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1LE_1LE1RG_0LA0RE_0LC1LE_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14272_03 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_0LE1RF_0RF1RC_1LG0LD_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14272_04 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_0LE1RF_0RF1RE_1LG0LD_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B C [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_14272_05 : ~halts (TM_from_str "1RB0LF_1RC---_0RD1RB_1RE0RA_1LA0LG_0RD0LD_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14272_06 : ~halts (TM_from_str "1RB0LF_1RC---_1LC1RD_1RG1LE_0RB0LA_0LE1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14272_07 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0LG_1RF1RE_0RB0RD_1LG1RF_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B E [1] [1] [0;0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14272_08 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RD_0LG1RE_0RC0LA_0LG0LB_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LD_0RG1LE_0LC0RA_0RG0RB_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14272_09 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_1RE1LD_0LG1RA_1RB0RE_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14272_10 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_1RG1LE_0RA1RC_0RG0LC_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14272_11 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_1RG1LE_0RA1RC_0RG0LF_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14272_12 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RF_1RG1LE_0RA1RC_0RG1LE_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14272_13 : ~halts (TM_from_str "1RB0LF_1RC---_1LD0RG_0LA0LE_0LE1RD_1LC1LB_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD0LG_0RA0RE_0RE1LD_1RC1RB_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14272_14 : ~halts (TM_from_str "1RB0LF_1RC---_1LD1LE_0LE0LC_0LA0RE_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC---_1RD1RE_0RE0RC_0RA0LE_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
