(* SBC7_17807.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17807) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17807_00 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LF_1LE1RB_1LF0LE_0LG1LB_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RF_1RE1LB_1RF0RE_0RG1RB_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17807_01 : ~halts (TM_from_str "1RB---_0RC0LE_1LB1RD_0RE0RC_1LF0LA_1LB0LG_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1RB1LD_0LE0LC_1RF0RA_1RB0RG_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17807_02 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_1LB0RG_1LC0RF_0LB1LA_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_1RB0LG_1RC0LF_0RB1RA_1LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17807_03 : ~halts (TM_from_str "1RB---_0RC0LE_1RD0LF_1LB1RG_1LC0RF_0LB1LA_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RE_1LD0RF_1RB1LG_1RC0LF_0RB1RA_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_17807_04 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RD_1LE1LF_1LC0LE_0LG0RA_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LD_1RE1RF_1RC0RE_0RG0LA_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G E [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17807_05 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1LD1RE_0LF1LB_1LC0RC_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_1RD1LE_0RF1RB_1RC0LC_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17807_06 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0LG_1LD1RE_1LF1LB_1LC0RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1LD0RG_1RD1LE_1RF1RB_1RC0LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17807_07 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0LF_0LE1RC_1LB1LC_0RA0LD_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0RF_0RE1LC_1RB1RC_0LA0RD_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17807_08 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE0RB_1RB1LF_1LC1LA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE0LB_1LB1RF_1RC1RA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17807_09 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_1LE0LG_0LA1LC_0RB1RD_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LF_1RE0RG_0RA1RC_0LB1LD_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17807_10 : ~halts (TM_from_str "1RB---_0RC0RE_1LD1LA_0RC0LF_1LF1RB_1LG1LC_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD1RA_0LC0RF_1RF1LB_1RG1RC_0LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G D [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17807_11 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0RA_1LE0LG_1RD0LF_1LD0RA_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1LD0LA_1RE0RG_1LD0RF_1RD0LA_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17807_12 : ~halts (TM_from_str "1RB---_0RC0RF_0LD0LG_1LE0LB_1RB1LC_1RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0RD0RG_1RE0RB_1LB1RC_1LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B C [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_17807_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF0LC_1LE1RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF0RC_1RE1LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_17807_14 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF1LC_0LF1RB_1LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF1RC_0RF1LB_1RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
