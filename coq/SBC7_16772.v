(* SBC7_16772.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16772) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16772_00 : ~halts (TM_from_str "1RB1RC_1LC---_0RE0LD_1RE1LB_1LF0RG_1RF0RA_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16772_01 : ~halts (TM_from_str "1RB1RC_1LC---_0RE0LD_1RE1LB_1LF0RG_1RF0RA_0RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_16772_02 : ~halts (TM_from_str "1RB1RC_1LC---_0RF0LD_0RE1LG_1RA1RC_0LA0RE_0LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16772_03 : ~halts (TM_from_str "1RB1RC_1LC---_0RF0LD_1RE1LB_1LE0RA_1LD0RG_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16772_04 : ~halts (TM_from_str "1RB1RC_1LC---_0RG1RD_0RA0LE_0LF1LE_1RD0LD_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=010 d1=110 d1a=1 *)
Lemma sbc7_16772_05 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RA_1RE0LC_1RF0LG_1LE1RB_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B A [1] [1] [0] [1] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_16772_06 : ~halts (TM_from_str "1RB1RC_1LC---_1RD0RA_1RE0LC_1RF0LG_1LG1RB_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G C B [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16772_07 : ~halts (TM_from_str "1RB1RC_1LC---_1RD1LD_1LE0RG_0LF0RC_0LG0LD_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LD1RD_1RE0LG_0RF0LC_0RG0RD_1RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16772_08 : ~halts (TM_from_str "1RB1RC_1LC---_1RE1RD_0LF0LE_1LF0RC_1RA1RG_0RD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16772_09 : ~halts (TM_from_str "1RB1RC_1LC---_1RE1RD_0RF0LE_1LF0RC_1RA0LG_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16772_10 : ~halts (TM_from_str "1RB1RC_1LC---_1RE1RD_0RF0LE_1LF0RC_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16772_11 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0LD_0LE0RC_0RC0LB_1LE1RG_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LF0RD_0RE0LC_0LC0RB_1RE1LG_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16772_12 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0LD_0LE0RD_0RC0LB_1LE1RG_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LF0RD_0RE0LD_0LC0RB_1RE1LG_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16772_13 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0LD_0RE0RD_1RA0LG_1LG0LA_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC---_1LF0RD_0LE0LD_1LA0RG_1RG0RA_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16772_14 : ~halts (TM_from_str "1RB1RC_1LC---_1RF0LD_0RE1LB_1LF0RF_0RA1LG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
