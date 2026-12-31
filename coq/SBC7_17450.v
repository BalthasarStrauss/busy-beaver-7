(* SBC7_17450.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17450) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17450_00 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RG_1LB1LE_0LF0LA_0RA1LD_1LF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LG_1RB1RE_0RF0RA_0LA1RD_1RF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17450_01 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0RE_1LB1LG_1LA0LA_1RB1LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD0LE_1RB1RG_1RA0RA_1LB1RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_17450_02 : ~halts (TM_from_str "1RB---_0RC1LF_0RD0RF_1LE0LA_1LB0LD_1LD0RG_1LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_0LD0LF_1RE0RA_1RB0RD_1RD0LG_1RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=8 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17450_03 : ~halts (TM_from_str "1RB---_0RC1LF_1LD0RD_0LE0RA_1RA0LB_0LG0LD_1LB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD0LD_0RE0LA_1LA0RB_0RG0RD_1RB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 8%nat C E G [0] [0] [1;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17450_04 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE0RF_1RA1LF_0LG0LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE0LF_1LA1RF_0RG0RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17450_05 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RB_0LE0RG_0RA1LC_0LD0LA_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LB_0RE0LG_0LA1RC_0RD0RA_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17450_06 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LG_1LE0RD_0LB1RD_0LG0LA_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RG_1RE0LD_0RB1LD_0RG0RA_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17450_07 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RB_0LE0LG_0RA1LF_1LD0LA_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LB_0RE0RG_0LA1RF_1RD0RA_0RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17450_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1RB0RE_1LG0LG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1LB0LE_1RG0RG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17450_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0LE_1LA1LF_1LG0LD_0RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0RE_1RA1RF_1RG0RD_0LG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17450_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RB_0LE0LA_1LB1LF_0LG1LD_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LB_0RE0RA_1RB1RF_0RG1RD_0LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17450_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RB_0LE0RA_1LG1LF_0LG1LD_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1LB_0RE0LA_1RG1RF_0RG1RD_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17450_12 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RF_1LE0LG_0RB1LF_1LD0LA_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LF_1RE0RG_0LB1RF_1RD0RA_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17450_13 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0RF_0RG1LF_0LG0LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE0LF_0LG1RF_0RG0RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17450_14 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LG_0RB1LG_0LF0RE_1RB1LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0RG_0LB1RG_0RF0LE_1LB1RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
