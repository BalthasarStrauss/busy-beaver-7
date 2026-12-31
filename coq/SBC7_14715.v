(* SBC7_14715.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14715) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_00 : ~halts (TM_from_str "1RB0RD_0LC---_0LF0LD_0RE1LG_1LC1RF_1RD1RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_01 : ~halts (TM_from_str "1RB0RD_0LC---_0RA1LD_0LE0RF_1RF0LC_0RG1LA_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_02 : ~halts (TM_from_str "1RB0RD_0LC---_0RD0LC_1LE1RG_1LF0RC_1RA1RC_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_03 : ~halts (TM_from_str "1RB0RD_0LC---_0RD0LD_1LE1RG_1LF0RC_1RA0RC_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_04 : ~halts (TM_from_str "1RB0RD_0LC---_0RE0LD_1RE1LG_1RF0LA_1LC0LA_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0LE0RD_1LE1RG_1LF0RA_1RC0RA_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_05 : ~halts (TM_from_str "1RB0RD_0LC---_0RF1LD_0LE0RF_1RF0LB_1LG0RB_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0LF1RD_0RE0LF_1LF0RB_1RG0LB_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_06 : ~halts (TM_from_str "1RB0RD_0LC---_0RF1LD_0LE0RF_1RF0LB_1LG0RF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_0LF1RD_0RE0LF_1LF0RB_1RG0LF_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_07 : ~halts (TM_from_str "1RB0RD_0LC---_1LF0LD_0RE0RB_1LF1RG_0LG0RA_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14715_08 : ~halts (TM_from_str "1RB0RD_0LC---_1LF1RD_1RE0LG_0RC0RF_0LD1RA_0RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_09 : ~halts (TM_from_str "1RB0RD_0LC---_1LG0LD_1RE0RB_1RF0LA_1LC0LA_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1RG0RD_1LE0LB_1LF0RA_1RC0RA_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_10 : ~halts (TM_from_str "1RB0RD_0LC---_1RB0LD_0RE1LF_1LF1RG_0LG0RA_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14715_11 : ~halts (TM_from_str "1RB0RD_0LC---_1RD0LC_1RE0LF_1LD0RG_0RE1LG_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_12 : ~halts (TM_from_str "1RB0RD_0LC---_1RD1LC_1RG0LE_0RA1LF_1RA1RC_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_13 : ~halts (TM_from_str "1RB0RD_0LC---_1RE1LD_0LE1LG_1RF0LB_1LA1LG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC---_1LE1RD_0RE1RG_1LF0RB_1RA1RG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14715_14 : ~halts (TM_from_str "1RB0RD_0LC---_1RF0LD_0RE0LG_1LB1RC_0RE1LD_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
