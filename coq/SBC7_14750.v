(* SBC7_14750.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14750) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14750_00 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LD0LG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RD0RG_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14750_01 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LD1LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RD1RG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14750_02 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1RE---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1LE---_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14750_03 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_1LF0RF_0RG---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_1RF0LF_0LG---_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14750_04 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_0LE0LG_1LF0RF_1RB---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_0RE0RG_1RF0LF_1LB---_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14750_05 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_1LE0LG_0LF0RB_0RA---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_1RE0RG_0RF0LB_0LA---_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14750_06 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_1LE0LG_1LF0RB_0RE---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_1RE0RG_1RF0LB_0LE---_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14750_07 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_1LE0LG_1LF0RB_1RD---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_1RE0RG_1RF0LB_1LD---_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14750_08 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LC1LD_1LE0LG_1LF0RB_1RE---_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC1LB_1RC1RD_1RE0RG_1RF0LB_1LE---_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14750_09 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RA_0LE---_1RF0LF_1RG0LB_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14750_10 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RA_0LE0RE_1RG0LF_0LB0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14750_11 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RA_0LE0RE_1RG0LF_0LB1RC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14750_12 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RA_0LE1RE_1RG0LF_0LB0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14750_13 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RA_0LE1RE_1RG0LF_1RC0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_14750_14 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD0RA_0LE1RG_1RF0LF_1RC0LB_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.
