(* SBC7_13818.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13818) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13818_00 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0LD_1LB1RB_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0RD_1RB1LB_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G C [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13818_01 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0LD_1LB1RB_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0RD_1RB1LB_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [0] [0;0;1] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_13818_02 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_0RF0RF_1LB1RB_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_0LF0LF_1RB1LB_1LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [0] [0;0;1] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13818_03 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_1LD0RF_1LB0RC_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_1RD0LF_1RB0LC_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13818_04 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_1LD0RF_1LB0RC_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_1RD0LF_1RB0LC_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13818_05 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_1LD0RF_1LB1RB_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_1RD0LF_1RB1LB_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13818_06 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_1LD0RF_1LB1RB_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_1RD0LF_1RB1LB_1RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13818_07 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_1LD0RF_1LB1RB_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_1RD0LF_1RB1LB_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13818_08 : ~halts (TM_from_str "1RB0LE_0LC0RD_0LG1LA_0RE---_1LD0RF_1LB1RB_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0RG1RA_0LE---_1RD0LF_1RB1LB_1LB1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=010010 d1a=- *)
Lemma sbc7_13818_09 : ~halts (TM_from_str "1RB0LE_0LC0RD_0RA1LA_1RE---_0LF0LB_1LG1RA_0RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_0LA1RA_1LE---_0RF0RB_1RG1LA_0LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B E [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13818_10 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB1RF_0RG---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13818_11 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA0LD_1RC1RF_0RB1RF_0RG---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13818_12 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA0LD_1RC1RF_1LA1RF_0RG---_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13818_13 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA0LD_1RC1RF_1LA1RF_0RG---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13818_14 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA0RC_1LE1LF_0LF1RG_0RC1LD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC0LD_1RA0LC_1RE1RF_0RF1LG_0LC1RD_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
