(* SBC7_20293.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20293) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111010 d1=111011 d1a=- *)
Lemma sbc7_20293_00 : ~halts (TM_from_str "1RB1RF_0LC1RG_1LD1LB_1LE0LD_0RA0RB_1LF1LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1RD1RB_1RE0RD_0LA0LB_1RF1RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [1;0;0] [0] [1;1;1;0;1;0] [1;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_20293_01 : ~halts (TM_from_str "1RB1RF_0LC1RG_1LF1LD_1LE0LC_1RA0LD_1RF0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC1LG_1RF1RD_1RE0RC_1LA0RD_1LF0LB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20293_02 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RD0RB_1LE1RB_1RA0LD_1LD---_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20293_03 : ~halts (TM_from_str "1RB1RF_0LC1RG_1RD0RB_1LE1RB_1RA0LD_1RG---_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20293_04 : ~halts (TM_from_str "1RB1RF_0RC---_0LC1LD_1LE0LC_1RA0RC_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20293_05 : ~halts (TM_from_str "1RB1RF_0RC---_0LC1LD_1LE0LC_1RA0RC_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20293_06 : ~halts (TM_from_str "1RB1RF_0RC---_0LD1RC_1RE1RG_1LF1LG_1LC0RA_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_0RD1LC_1LE1LG_1RF1RG_1RC0LA_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20293_07 : ~halts (TM_from_str "1RB1RF_0RC---_1LB0LD_1LE0LG_1RG1LF_0LD0RE_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G E [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=110100 d1=100100 d1a=- *)
Lemma sbc7_20293_08 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RA_1LE0LD_0LG0RF_1RE0LC_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LA_1RE0RD_0RG0LF_1LE0RC_1LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G E [0] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20293_09 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RF_0LE0LG_1RB1LC_0LE0RG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LF_0RE0RG_1LB1RC_0RE0LG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20293_10 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RF_0LE1LG_1RB1LC_0LA0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LF_0RE1RG_1LB1RC_0RA0RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20293_11 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RF_0LE1LG_1RB1LC_0LE0LG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LF_0RE1RG_1LB1RC_0RE0RG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20293_12 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RF_0LE1LG_1RB1LC_0LE0LG_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LF_0RE1RG_1LB1RC_0RE0RG_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20293_13 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RE_0LE1LA_1RF0LF_0RC0RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20293_14 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RE_0LE1LA_1RF0LF_0RC0RG_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
