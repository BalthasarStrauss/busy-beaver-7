(* SBC7_16340.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16340) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16340_00 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE0RE_0LA1RB_0LG1LG_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE0LE_0RA1LB_0RG1RG_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16340_01 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE1RC_1LA1LF_0LA0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE1LC_1RA1RF_0RA0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16340_02 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE1RC_1LA1LF_0LA0LG_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE1LC_1RA1RF_0RA0RG_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16340_03 : ~halts (TM_from_str "1RB1LF_0LC---_0RD1RC_1LE1RC_1LA1RF_0LA0LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LD1LC_1RE1LC_1RA1LF_0RA0RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16340_04 : ~halts (TM_from_str "1RB1LF_0LC---_0RE1RD_0RE0LB_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16340_05 : ~halts (TM_from_str "1RB1LF_0LC---_0RF1RD_0RE0LG_1LC0RG_0LD1LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_0LF1LD_0LE0RG_1RC0LG_0RD1RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16340_06 : ~halts (TM_from_str "1RB1LF_0LC---_0RG1RD_0RE0LF_1RF1RC_0LA0LD_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16340_07 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RA_0RG1LD_0LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LA_0LG1RD_0RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16340_08 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LE_0LA0RG_0LD1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RE_0RA0LG_0RD1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16340_09 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0LG_0LA0LD_1RF1LE_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0RG_0RA0RD_1LF1RE_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16340_10 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RB_0LA0RE_0LG1LD_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0LB_0RA0LE_0RG1RD_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16340_11 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC0RB_0LA0RE_0LG1LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC0LB_0RA0LE_0RG1RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_16340_12 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1LE_0LA1RE_1LG0LG_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1RE_0RA1LE_1RG0RG_0LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16340_13 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1RD_1LA1LF_0LA0LG_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1LD_1RA1RF_0RA0RG_0LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16340_14 : ~halts (TM_from_str "1RB1LF_0LC---_1LE1RD_0RC1RD_1LA1LF_0LA0LG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0RC---_1RE1LD_0LC1LD_1RA1RF_0RA0RG_1RD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
