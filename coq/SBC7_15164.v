(* SBC7_15164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15164_00 : ~halts (TM_from_str "1RB0RG_1LC---_1LF1RD_1RG0LE_0RC1LF_0LD0RA_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15164_01 : ~halts (TM_from_str "1RB0RG_1LC---_1RA0LD_1RE1LG_0RF0LA_1LB1RD_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_15164_02 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_0LB1RB_1RA0RF_0RE0RA_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F G [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15164_03 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_1LC0RF_1RA1RC_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15164_04 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LB_1LG0RF_1RA1RC_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15164_05 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LD_1LC0RF_1RA1RC_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15164_06 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LE_1LC0RF_1RA1RC_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15164_07 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LE_1LC0RF_1RA1RC_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15164_08 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LE_1LC0RF_1RA1RC_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15164_09 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LE_1LC0RF_1RA1RC_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_15164_10 : ~halts (TM_from_str "1RB0RG_1LC---_1RE0LD_1LC1LF_1RA0RF_1RE0LC_1RG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC---_1LE0RD_1RC1RF_1LA0LF_1LE0RC_1LG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G F D [0] [1] [1] [1] [0;0;1] [0;1;1] [1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15164_11 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD0RC_1LE---_1RF0LF_1LA0RG_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD0LC_1RE---_1LF0RF_1RA0LG_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15164_12 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RA_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15164_13 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15164_14 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD0RC_1RE1LF_0RB0LC_0LE1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD0LC_1LE1RF_0LB0RC_0RE1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
