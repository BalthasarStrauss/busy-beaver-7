(* SBC7_17700.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17700) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17700_00 : ~halts (TM_from_str "1RB---_1RC0LE_0RD1RE_1LE1RC_0LF0RG_0RB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD1LE_1RE1LC_0RF0LG_0LB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_17700_01 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0RD_0RF0LB_1LF0RA_0LA1LG_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD0LD_0LF0RB_1RF0LA_0RA1RG_0RD0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E G [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17700_02 : ~halts (TM_from_str "1RB---_1RC0LF_1LD0RE_1LB0LD_1RB0RG_0RD0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD0LE_1RB0RD_1LB0LG_0LD0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17700_03 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RE_1LB0LD_0LE0RA_0RD0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LE_1RB0RD_0RE0LA_0LD0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17700_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LE_0LA0RE_0LB1RF_1LB1RC_1LC1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RE_0RA0LE_0RB1LF_1RB1LC_1RC1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17700_05 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_0RC1LE_1LF1RE_1LB1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_0LC1RE_1RF1LE_1RB1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17700_06 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_1RB0LE_1RB0LF_1LE0LG_0LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_1LB0RE_1LB0RF_1RE0RG_0RD1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17700_07 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RA_1RC1RE_1LF1RE_1LB1LG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LA_1LC1LE_1RF1LE_1RB1RG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17700_08 : ~halts (TM_from_str "1RB---_1RC0RC_1RD0RA_1LE0LG_1RB0LF_1LD1LD_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LC_1LD0LA_1RE0RG_1LB0RF_1RD1RD_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17700_09 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1LD_1LE1RB_1LC1LF_1LG1LA_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LD_0LD1RD_1RE1LB_1RC1RF_1RG1RA_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17700_10 : ~halts (TM_from_str "1RB---_1RC0RF_1LC1LD_1RF0LE_0LB1RF_1LG1RB_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RC1RD_1LF0RE_0RB1LF_1RG1LB_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17700_11 : ~halts (TM_from_str "1RB---_1RC0RF_1LC1LD_1RF0LE_0LB1RG_1LE1RB_1LG1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RC1RD_1LF0RE_0RB1LG_1RE1LB_1RG1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B E [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17700_12 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RC_0LB1LE_1LF0LD_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LC_0RB1RE_1RF0RD_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17700_13 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RC_1LF1LE_0LG0LD_0RF1RB_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LC_1RF1RE_0RG0RD_0LF1LB_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17700_14 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LB_1LF1LE_1LD0LD_1LA0RG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RB_1RF1RE_1RD0RD_1RA0LG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
