(* SBC7_15094.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15094) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_00 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LE_1LC0RF_1RA1RC_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_01 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LE_1LC0RF_1RA1RC_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_02 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_1LC1LE_1LC0RF_1RA1RC_0RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_03 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LC1RA_0RF1LA_1RD1RC_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_04 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_05 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LE0RA_0RF0LB_1LG0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LE1RD_0RE0LA_0LF0RB_1RG0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_06 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LE0RA_0RF0LB_1LG0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LE1RD_0RE0LA_0LF0RB_1RG0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15094_07 : ~halts (TM_from_str "1RB0RG_0LC---_1RE1LD_0LE1LB_0RF0LG_1LB1RE_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LE1RD_0RE1RB_0LF0RG_1RB1LE_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_08 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_0RE0LG_1LB1RC_0RE1LA_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_09 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_0RE1LG_1LB1RC_0RE1RB_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_10 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_0RE1RB_1LB1RC_0LG0LA_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_11 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_0RE1RB_1LB1RC_0RE0LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_12 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_0RE1RB_1LB1RC_0RE1LA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_13 : ~halts (TM_from_str "1RB0RG_0LC---_1RF0LD_0RE1RB_1LB1RC_0RE1LG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15094_14 : ~halts (TM_from_str "1RB0RG_0LC---_1RF1LD_1LE0RE_0LC1RF_0RD1LA_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0RC---_1LF1RD_1RE0LE_0RC1LF_0LD1RA_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
