(* SBC7_12845.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12845) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12845_00 : ~halts (TM_from_str "1RB---_1LC0RE_1RG1LD_0RE1RF_0RG0LF_1LC0RC_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12845_01 : ~halts (TM_from_str "1RB---_1LC0RF_0LA1LD_0LE1LG_0RF0LC_0RB1LA_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RA1RD_0RE1RG_0LF0RC_0LB1RA_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G C [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12845_02 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA1RC_0RG0LD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12845_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA1RF_0RG0LC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12845_04 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_0LE1LA_1RF0LG_1LG0RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LA1RD_0RE1RA_1LF0RG_1RG0LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12845_05 : ~halts (TM_from_str "1RB---_1LC0RF_0RF1LD_1LE1LG_0LB0LD_0LG1LA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LF1RD_1RE1RG_0RB0RD_0RG1RA_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12845_06 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LG_0LB0LD_1RB1LA_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RG_0RB0RD_1LB1RA_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12845_07 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LG_0LC1LG_1RE1RB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RG_0RC1RG_1LE1LB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12845_08 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LG_1RB0LD_1RB1LA_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RG_1LB0RD_1LB1RA_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12845_09 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1RC1LE_0LB0LG_1RB1LA_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1LC1RE_0RB0RG_1LB1RA_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12845_10 : ~halts (TM_from_str "1RB---_1LC0RF_1LB0LD_1LE0LG_1RB0LA_0RB1LG_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RB0RD_1RE0RG_1LB0RA_0LB1RG_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12845_11 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE1RG_0LC0RA_0RE1RA_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12845_12 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LD_1LE1LE_1LF0LG_0RB1LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RD_1RE1RE_1RF0RG_0LB1RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12845_13 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0LD_0LC0RA_1RB0LG_0RG1LA_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0RD_0RC0LA_1LB0RG_0LG1RA_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12845_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LF1LD_1LE0LG_0LB0LD_1RB1LA_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RF1RD_1RE0RG_0RB0RD_1LB1RA_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
