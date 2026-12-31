(* SBC7_18703.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18703) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18703_00 : ~halts (TM_from_str "1RB0LF_1LB1RC_1RG0RD_1RE1RG_0LA---_1LA1RF_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_18703_01 : ~halts (TM_from_str "1RB0LF_1LC---_0LA1LD_0RE0LB_1LF1RF_1LG1RG_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [0;1;1] [1] [0;1;1;0;1;0] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18703_02 : ~halts (TM_from_str "1RB0LF_1LC---_0LD1LC_1RD1RE_0RA0RF_1RG0RG_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18703_03 : ~halts (TM_from_str "1RB0LF_1LC---_0LE0RD_0RF0LB_1RF1LC_0RG0LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18703_04 : ~halts (TM_from_str "1RB0LF_1LC---_0RA0RD_1RG1LE_0LF1LC_1LD1RC_1RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18703_05 : ~halts (TM_from_str "1RB0LF_1LC---_0RD0LB_1RG1LE_1LF0RF_0LD0LC_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0LD0RB_1LG1RE_1RF0LF_0RD0RC_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18703_06 : ~halts (TM_from_str "1RB0LF_1LC---_1LG1RD_1LG1RE_1RF1RA_0RG0RE_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18703_07 : ~halts (TM_from_str "1RB0LF_1LC---_1RA0LD_1LE1LC_1RF0LD_1RG0RF_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18703_08 : ~halts (TM_from_str "1RB0LF_1LC---_1RA0RD_1RC1RE_0LF0LC_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18703_09 : ~halts (TM_from_str "1RB0LF_1LC---_1RC1RD_1LA0RE_1RF1RG_0LC1RD_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18703_10 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0LD_1RE1LG_1RF0RE_1LC0RD_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18703_11 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0RD_0RB1LC_1LA0RC_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LE0LD_0LB1RC_1RA0LC_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18703_12 : ~halts (TM_from_str "1RB0LF_1LC---_1RF0RD_0RF1LE_0LB0LA_1LE0RG_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18703_13 : ~halts (TM_from_str "1RB0LF_1LC0LA_0LB1RD_0RF0RE_0RC0RG_0LA1LE_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18703_14 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA1RD_0RG0RE_0LF1RA_0RB1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
