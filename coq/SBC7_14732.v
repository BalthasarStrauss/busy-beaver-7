(* SBC7_14732.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14732) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14732_00 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RF0RD_0LE0RF_1LB1RC_0RE1LA_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14732_01 : ~halts (TM_from_str "1RB0RD_0LC1RG_1RF1LD_0LE1RF_0RF0LB_1LB1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC1LG_1LF1RD_0RE1LF_0LF0RB_1RB1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14732_02 : ~halts (TM_from_str "1RB0RD_0RC---_0LD0LC_1RE0RF_1LF0LG_1RA1LD_0LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_0RD0RC_1LE0LF_1RF0RG_1LA1RD_0RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110100 d1=110000 d1a=1 *)
Lemma sbc7_14732_03 : ~halts (TM_from_str "1RB0RD_0RC---_0LD0RA_1RE1LC_1LE0LF_1RB0LG_1LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_0RD0LA_1LE1RC_1RE0RF_1LB0RG_1RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F D [0] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;1;0;0;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14732_04 : ~halts (TM_from_str "1RB0RD_0RC---_0LD1RA_1RE0LG_0RF0RC_1LC1RD_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14732_05 : ~halts (TM_from_str "1RB0RD_0RC---_0RD0RA_1RE1RC_0LE0LF_1RG1LF_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14732_06 : ~halts (TM_from_str "1RB0RD_0RC---_0RD1RE_0RE1LG_1LF0LA_1LD0LF_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_0LD1LE_0LE1RG_1RF0RA_1RD0RF_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14732_07 : ~halts (TM_from_str "1RB0RD_0RC---_1LB1RD_1LE1RA_0LG0LF_0LE1LE_1RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=011 *)
Lemma sbc7_14732_08 : ~halts (TM_from_str "1RB0RD_0RC---_1LC0LD_1RE1LF_1RA0LE_1LG0LD_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RC0RD_1LE1RF_1LA0RE_1RG0RD_1LD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [1] [1] [0;1;0;1] [0;1;1;1] [1;1;1;1] [0;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14732_09 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0RD_0LE1LB_1RB1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD0LD_0RE1RB_1LB1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14732_10 : ~halts (TM_from_str "1RB0RD_0RC---_1LD0RD_0LE1LB_1RG1LF_0LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD0LD_0RE1RB_1LG1RF_0RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14732_11 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LA_0LE0LC_1LG0RF_1RE1LF_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RA_0RE0RC_1RG0LF_1LE1RF_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14732_12 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LF_0LE1RF_1RB1LC_0RA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RF_0RE1LF_1LB1RC_0LA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14732_13 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LF_0LE1RF_1RB1LC_0RA0LG_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RF_0RE1LF_1LB1RC_0LA0RG_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14732_14 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LF_0LE1RG_1RB1LC_0RA0LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RF_0RE1LG_1LB1RC_0LA0RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
