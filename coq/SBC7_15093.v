(* SBC7_15093.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15093) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15093_00 : ~halts (TM_from_str "1RB0RG_0LC---_1RD0LD_0RE1LF_1LB1RC_0RC0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15093_01 : ~halts (TM_from_str "1RB0RG_0LC---_1RD0LD_0RE1LF_1LB1RC_0RG0RA_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15093_02 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1LC_0LF0RE_1RA1LD_1RE1LC_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15093_03 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1LC_0LF0RE_1RA1LD_1RE1LC_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15093_04 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1LC_0LF0RE_1RA1LD_1RE1RB_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15093_05 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1LC_0LF0RE_1RA1LD_1RE1RB_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15093_06 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1LC_0RF0RE_1RA0LD_1LB1RB_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15093_07 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1LC_1LE0RC_0RD1LF_1LG1LA_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LD1RC_1RE0LC_0LD1RF_1RG1RA_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15093_08 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1LC_1RA0RE_1RA1LF_0LC0RD_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15093_09 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1LC_1RA0RE_1RA1LF_0LC0RE_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15093_10 : ~halts (TM_from_str "1RB0RG_0LC---_1RD1LC_1RA1LE_0LC1RF_0LC0RD_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15093_11 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_0LC1RG_1RF0RF_1RA1RA_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15093_12 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_0LC1RG_1RF1LD_1RA1RA_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15093_13 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_0RC1LF_0RF0LD_1LG0RD_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15093_14 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LD_1RF0RF_1RA1RC_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
