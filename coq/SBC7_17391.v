(* SBC7_17391.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17391) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17391_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_0LE0LE_1RA0LG_0RD0RA_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RC_0RE0RE_1LA0RG_0LD0LA_0LD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17391_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0LD_0LC0RE_1RB0LG_0RG0LA_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0RD_0RC0LE_1LB0RG_0LG0RA_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17391_02 : ~halts (TM_from_str "1RB---_1LC0RF_1RF0LD_1LE1LA_1RB0LG_1RB1RE_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LF0RD_1RE1RA_1LB0RG_1LB1LE_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17391_03 : ~halts (TM_from_str "1RB---_1LC0RG_0LD0RC_1RE1LF_0RB0LC_0LE0LA_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RD0LC_1LE1RF_0LB0RC_0RE0RA_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17391_04 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1RD_0RB0LC_1RB1LF_0LD1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RE1LD_0LB0RC_1LB1RF_0RD1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17391_05 : ~halts (TM_from_str "1RB---_1LC0RG_0RA0LD_1LE0RA_1LF0LG_1LA1LA_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LA0RD_1RE0LA_1RF0RG_1RA1RA_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17391_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1LE0LF_0RD0LB_1RA0LE_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RC_1RE0RF_0LD0RB_1LA0RE_0LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17391_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0RD_0LF1RE_0RC0RG_0LA1LG_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD0LD_0RF1LE_0LC0LG_0RA1RG_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C B D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17391_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0LC1LA_1LF0LA_1RB0RG_0RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE0RD_0RC1RA_1RF0RA_1LB0LG_0LF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17391_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_1LE1RB_1LF0LG_1LA0RD_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE0RD_1RE1LB_1RF0RG_1RA0LD_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17391_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RE1LD_0LC1LF_1RC1RB_0LG1LC_1RA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE1RD_0RC1RF_1LC1LB_0RG1RC_1LA1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [1] [1] [1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17391_11 : ~halts (TM_from_str "1RB---_1LC1LG_0LE1RD_0RB0LC_0RA1LF_0LD1RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RE1LD_0LB0RC_0LA1RF_0RD1LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17391_12 : ~halts (TM_from_str "1RB---_1LC1LG_0LF0RD_0LA1RE_0RB0LC_1LD1LA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_0RF0LD_0RA1LE_0LB0RC_1RD1RA_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17391_13 : ~halts (TM_from_str "1RB---_1LC1LG_1LE0RD_0RF1RC_0LA1LD_1LB1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RG_1RE0LD_0LF1LC_0RA1RD_1RB1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17391_14 : ~halts (TM_from_str "1RB---_1LC1RB_1LB1LD_0LE1LG_1LF0RF_1RE1LA_1RG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_1RB1RD_0RE1RG_1RF0LF_1LE1RA_1LG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.
