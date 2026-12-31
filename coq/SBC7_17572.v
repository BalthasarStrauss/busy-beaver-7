(* SBC7_17572.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17572) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17572_00 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0RA_0RA1LF_1LG0LG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE0LA_0LA1RF_1RG0RG_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17572_01 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE0RF_1RG1LF_0LG0LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE0LF_1LG1RF_0RG0RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17572_02 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RB_0LE1RB_1RA1LF_0LG0LA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LB_0RE1LB_1LA1RF_0RG0RA_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17572_03 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RG_1LB1LF_0RF0LD_1LE0LA_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0LG_1RB1RF_0LF0RD_1RE0RA_0RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17572_04 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LB_1LE1RE_0RC1LF_0LE1LG_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RB_1RE1LE_0LC1RF_0RE1RG_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F G [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17572_05 : ~halts (TM_from_str "1RB---_0RC1RF_1RD1LF_1LE1RB_1LC0LE_1LG0LD_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LF_1LD1RF_1RE1LB_1RC0RE_1RG0RD_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17572_06 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1LG_1LE1LF_0LF0LC_0RA0LE_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1RD1RG_1RE1RF_0RF0RC_0LA0RE_1LB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17572_07 : ~halts (TM_from_str "1RB---_1LB0RC_1RD1LD_0LE0RG_0LF0RA_1LC0LE_1RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1LD1RD_0RE0LG_0RF0LA_1RC0RE_1LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_17572_08 : ~halts (TM_from_str "1RB---_1LB0RC_1RG0RD_1LE1RB_1LF1LA_1LG0LE_0RD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB0LC_1LG0LD_1RE1LB_1RF1RA_1RG0RE_0LD1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_17572_09 : ~halts (TM_from_str "1RB---_1LB1RC_1RE0LD_1LC0LE_1LF0RG_0LG1LF_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RB1LC_1LE0RD_1RC0RE_1RF0LG_0RG1RF_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F G [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17572_10 : ~halts (TM_from_str "1RB---_1LC0LA_1RF0LD_1LE1RG_1LC0LB_0LB0RD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RA_1LF0RD_1RE1LG_1RC0RB_0RB0LD_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_17572_11 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0LD_1LE1LB_1LC0LF_1RA0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF0RD_1RE1RB_1RC0RF_1LA0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B F [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17572_12 : ~halts (TM_from_str "1RB---_1LC0LB_1RF1LD_0LE0LF_0RC0RD_1LG1RE_1LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF1RD_0RE0RF_0LC0LD_1RG1LE_1RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_17572_13 : ~halts (TM_from_str "1RB---_1LC0LC_1LD1RD_0RG1LE_0LD1LF_0LG1LA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RD1LD_0LG1RE_0RD1RF_0RG1RA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [1] [1] [0;1;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17572_14 : ~halts (TM_from_str "1RB---_1LC0LC_1LE0RD_1RC0RB_1LF1LF_0LG0RF_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RE0LD_1LC0LB_1RF1RF_0RG0LF_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [0;1;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.
