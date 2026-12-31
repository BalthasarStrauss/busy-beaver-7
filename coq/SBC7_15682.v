(* SBC7_15682.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15682) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15682_00 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1LE_1LB0RG_0LF0RC_0LA0LE_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1RE_1RB0LG_0RF0LC_0RA0RE_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15682_01 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1LE_1LD1LE_0RF1LG_1LG0LA_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1RE_1RD1RE_0LF1RG_1RG0RA_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15682_02 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RA_1LE0RG_0LF1LF_0LA0LE_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LA_1RE0LG_0RF1RF_0RA0RE_0LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_15682_03 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RD_1LE1LG_0LF1RG_0LA0LE_1LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LD_1RE1RG_0RF1LG_0RA0RE_1RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D D E [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15682_04 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RF_1LE0RG_0LF0RA_0LA0LE_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LF_1RE0LG_0RF0LA_0RA0RE_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15682_05 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RF_1LE0RG_0LF0RA_0LA0LE_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LF_1RE0LG_0RF0LA_0RA0RE_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_15682_06 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RG_0LE1LF_1LC0RB_0LA0LE_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [0;1] [0] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15682_07 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RG_1LE1LB_0LF0LB_0LA0LE_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LG_1RE1RB_0RF0RB_0RA0RE_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15682_08 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RG_1LE1LB_0LF0LG_0LA0LE_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LG_1RE1RB_0RF0RG_0RA0RE_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15682_09 : ~halts (TM_from_str "1RB1LD_0RC---_0RD1RG_1LE1LG_0LF0LB_0LA0LE_0RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0LD1LG_1RE1RG_0RF0RB_0RA0RE_0LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15682_10 : ~halts (TM_from_str "1RB1LD_0RC---_1LB0RD_1LE0RG_0LF1LF_0LA0LE_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1RB0LD_1RE0LG_0RF1RF_0RA0RE_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15682_11 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0LD_0RE0LD_1RG1LF_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15682_12 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0LD_0RE0LD_1RG1LF_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15682_13 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0LD_0RE1LB_1RG1LF_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15682_14 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0LE_0LA0RE_0RF0LC_1LE1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
