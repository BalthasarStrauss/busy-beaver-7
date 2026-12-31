(* SBC7_17811.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17811) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17811_00 : ~halts (TM_from_str "1RB---_1LB1RC_1RD0RB_1LE1LF_1LF1LE_1RB0LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1LD0LB_1RE1RF_1RF1RE_1LB0RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_17811_01 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0LD_1LE1LB_1LC0LF_1RA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF0RD_1RE1RB_1RC0RF_1LA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B F [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17811_02 : ~halts (TM_from_str "1RB---_1LC0LD_0RE1RD_0LF1RC_1LD1RC_1RB1LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0LE1LD_0RF1LC_1RD1LC_1LB1RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17811_03 : ~halts (TM_from_str "1RB---_1LC0LF_0LA0RD_0RE1RD_1LE1LB_1LB0LG_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RA0LD_0LE1LD_1RE1RB_1RB0RG_0LC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17811_04 : ~halts (TM_from_str "1RB---_1LC0LF_0LA0RD_0RE1RD_1LE1LB_1LB0LG_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RA0LD_0LE1LD_1RE1RB_1RB0RG_1LB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17811_05 : ~halts (TM_from_str "1RB---_1LC0LF_0LA1RD_1RE0LE_1LG0RF_0LG1LB_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RA1LD_1LE0RE_1RG0LF_0RG1RB_0LD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17811_06 : ~halts (TM_from_str "1RB---_1LC0LF_0RD0RD_0RE1RD_1LE1LB_1LG0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0LD0LD_0LE1LD_1RE1RB_1RG0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_17811_07 : ~halts (TM_from_str "1RB---_1LC0LF_1LF0RD_0LA1RE_0RC1RG_0LG0LC_1LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RF0LD_0RA1LE_0LC1LG_0RG0RC_1RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F C [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17811_08 : ~halts (TM_from_str "1RB---_1LC0LG_0LA0RD_1RF0LE_0RD1LA_1LE0RG_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RA0LD_1LF0RE_0LD1RA_1RE0LG_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17811_09 : ~halts (TM_from_str "1RB---_1LC0LG_0LF0RD_0LA1RE_0RB0LC_1LD1LG_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RF0LD_0RA1LE_0LB0RC_1RD1RG_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17811_10 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0RD_0LA1RE_1LF0RG_1RB1LA_0LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD0LD_0RA1LE_1RF0LG_1LB1RA_0RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17811_11 : ~halts (TM_from_str "1RB---_1LC0LG_1RB0RD_0LF1RE_1LF0RC_1LB0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LB0LD_0RF1LE_1RF0LC_1RB0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_17811_12 : ~halts (TM_from_str "1RB---_1LC0LG_1RB0RD_0LF1RE_1LF0RC_1LB1LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LB0LD_0RF1LE_1RF0LC_1RB1RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E D G [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17811_13 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_1LB1LA_1LC0RF_1RE0RF_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_1RB1RA_1RC0LF_1LE0LF_0RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17811_14 : ~halts (TM_from_str "1RB---_1LC0RC_0LG0RD_0RE0LD_0LF0LA_0RB0LC_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RG0LD_0LE0RD_0RF0RA_0LB0RC_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
