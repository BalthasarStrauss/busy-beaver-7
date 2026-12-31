(* SBC7_14147.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14147) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14147_00 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LA_1LE0RC_1LF1LB_1LC1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0RA_1RE0LC_1RF1RB_1RC1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_14147_01 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LE_1RE0RC_1LA1RG_0LG0LC_1RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C G [0] [0] [0;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14147_02 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LG_1LE1RF_0LF1RA_1RC0RG_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14147_03 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RA_1LD1LE_0LA0LB_0LG1RF_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0LA_1RD1RE_0RA0RB_0RG1LF_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14147_04 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RA_1LD1LE_0LF1LC_1RB0LG_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0LA_1RD1RE_0RF1RC_1LB0RG_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14147_05 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RA_1LE0LA_1LD1RC_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0LA_1RE0RA_1RD1LC_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14147_06 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RA_1LE1RD_0LF0RG_1LG1LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_0LD0LA_1RE1LD_0RF0LG_1RG1RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14147_07 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG1LE_1RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14147_08 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RB_1RE1RA_0LF0RG_1RB1LG_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14147_09 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RB_1RE1RA_0LF1LD_1RB1LG_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14147_10 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RB_1RE1RA_0LF1LG_1RB1LG_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14147_11 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RB_1RE1RF_0LF0RG_1RB1LG_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_14147_12 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0RE_1LE1RA_1RF0LG_0RD1LE_0LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14147_13 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LA_1LE1RF_1RC1RA_0RG1LE_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14147_14 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LD_0RE0LD_1LF1RF_1RG1RB_1LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
