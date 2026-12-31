(* SBC7_14492.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14492) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14492_00 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RB0LD_1LE1RG_1RB0LF_1LD0RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LB0RD_1RE1LG_1LB0RF_1RD0LC_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14492_01 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RC0LD_1LE0RG_1RF0LF_1LD0RA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LC0RD_1RE0LG_1LF0RF_1RD0LA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14492_02 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE0RC_1LC0LG_0LA1LA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE0LC_1RC0RG_0RA1RA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_14492_03 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1LF0LG_1LB0RE_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1RF0RG_1RB0LE_0RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0] [0] [0;1;0] [1;1;0] [0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14492_04 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RA0LF_0LC1LC_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LA0RF_0RC1RC_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14492_05 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RA0LF_0LC1LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LA0RF_0RC1RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14492_06 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB0LF_0LC0RE_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB0RF_0RC0LE_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14492_07 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RG0LD_1LE---_1RB1LF_1RG0LC_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_0LG0RD_1RE---_1LB1RF_1LG0RC_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14492_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE---_0LB0LF_1LG0LG_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE---_0RB0RF_1RG0RG_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14492_09 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LG_0LB0LF_1LG---_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0RG_0RB0RF_1RG---_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14492_10 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1RE_0LB0LF_1LD0LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE1LE_0RB0RF_1RD0RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14492_11 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1RF_0LB0LF_1LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE1LF_0RB0RF_1RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14492_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE1RG_0LB0LF_1LD---_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE1LG_0RB0RF_1RD---_1RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14492_13 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA1RD_0LB0LE_1LF1RF_1LD0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA1LD_0RB0RE_1RF1LF_1RD0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14492_14 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LD0LC_0LE0LF_1RE1LB_1LG---_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LA_1RD0RC_0RE0RF_1LE1RB_1RG---_1RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
