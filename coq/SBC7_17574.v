(* SBC7_17574.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17574) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17574_00 : ~halts (TM_from_str "1RB---_1LC0LG_0RG0RD_0LF1RE_1LF0RC_1LB1LD_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0LG0LD_0RF1LE_1RF0LC_1RB1RD_0RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17574_01 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LB_0RA0RF_0LD0RC_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RB_0LA0LF_0RD0LC_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17574_02 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LB_0RA0RF_0LF0RC_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RB_0LA0LF_0RF0LC_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17574_03 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LB_0RA0RF_0RG0RC_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RB_0LA0LF_0LG0LC_0RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17574_04 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LB_0RA0RF_1RE0RF_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RB_0LA0LF_1LE0LF_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17574_05 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LB_1RA0RF_0LE0RC_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RB_1LA0LF_0RE0LC_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17574_06 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0LE1LA_0RC0LF_1LG1RE_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_0RE1RA_0LC0RF_1RG1LE_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B A [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=010011 d1a=01 *)
Lemma sbc7_17574_07 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0LE1LA_0RC0RD_1LG1RE_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_0RE1RA_0LC0LD_1RG1LE_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C B [0] [1] [1;1;0] [1] [0;0;0;0;1;1] [0;1;0;0;1;1] [1;1;0;1;1;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_17574_08 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_0LE1LA_0RC0RD_1LG1RE_1LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_0RE1RA_0LC0LD_1RG1LE_1RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B A [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17574_09 : ~halts (TM_from_str "1RB---_1LC0RA_0RF0LD_1LE1LD_0LC0LE_1RF1RG_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_0LF0RD_1RE1RD_0RC0RE_1LF1LG_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17574_10 : ~halts (TM_from_str "1RB---_1LC0RB_0RG0LD_1LE1LA_0RF0LC_1RB1LA_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0LG0RD_1RE1RA_0LF0RC_1LB1RA_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17574_11 : ~halts (TM_from_str "1RB---_1LC0RC_0LA1RD_1LF0RE_0LF1LG_1RG1LF_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RA1LD_1RF0LE_0RF1RG_1LG1RF_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17574_12 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0LE0RD_1RF1LG_0RA0LC_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RF0RD_0RE0LD_1LF1RG_0LA0RC_1RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D C [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17574_13 : ~halts (TM_from_str "1RB---_1LC0RD_1RA0LD_0LC1LE_0LF1LG_1RE0LG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1LA0RD_0RC1RE_0RF1RG_1LE0RG_1LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17574_14 : ~halts (TM_from_str "1RB---_1LC0RE_1LD0LC_0LE0LG_1RF1RA_1RB1LD_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LE_1RD0RC_0RE0RG_1LF1LA_1LB1RD_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
