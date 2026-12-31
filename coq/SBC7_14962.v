(* SBC7_14962.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14962) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_00 : ~halts (TM_from_str "1RB0RF_0LC---_1RF1RD_0LE0RA_0RB0LF_0RG1LD_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_01 : ~halts (TM_from_str "1RB0RF_0LC---_1RF1RD_0LE0RA_1LD0LF_0RG1LD_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_02 : ~halts (TM_from_str "1RB0RF_0LC---_1RF1RD_0LE0RA_1RB0LF_0RG1LD_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_03 : ~halts (TM_from_str "1RB0RF_0LC---_1RG0LD_0RE1RB_1LF1RC_0LC0RD_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_04 : ~halts (TM_from_str "1RB0RF_0LC---_1RG1LD_0LE1LC_0RF0LB_1LB1RG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LG1RD_0RE1RC_0LF0RB_1RB1LG_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_05 : ~halts (TM_from_str "1RB0RF_0LC---_1RG1LD_0LE1RG_0RF0LB_1LB0RB_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LG1RD_0RE1LG_0LF0RB_1RB0LB_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_06 : ~halts (TM_from_str "1RB0RF_0LC---_1RG1LD_0LE1RG_0RF0LB_1LB1LG_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1LG1RD_0RE1LG_0LF0RB_1RB1RG_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_07 : ~halts (TM_from_str "1RB0RF_0LC---_1RG1RD_0LE1RC_0RF0LE_1LB0RG_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_14962_08 : ~halts (TM_from_str "1RB0RF_0LC0LA_1LD1LB_0RE0RB_0RG1RF_1RG---_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_09 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RD0LD_0RE0RG_1LA1RC_1LB0RD_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_10 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RD0LD_0RE1LA_1LA1RC_1LB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_11 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RD0LD_0RE1LA_1LB1RC_0LD0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_12 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RD0LD_0RE1LA_1LB1RC_0LG0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_13 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RD0LD_0RE1LA_1LB1RC_1LB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14962_14 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RD0LD_0RE1LA_1LB1RC_1RB0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
