(* SBC7_17745.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17745) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17745_00 : ~halts (TM_from_str "1RB---_0LC0RC_0LD0LB_1LE1LG_1LF0RG_0RE1RA_1LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LC_0RD0RB_1RE1RG_1RF0LG_0LE1LA_1RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17745_01 : ~halts (TM_from_str "1RB---_0LC0RD_0LF1LA_0RE1LB_1LC1RB_1LG0RB_0RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_0RF1RA_0LE1RB_1RC1LB_1RG0LB_0LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17745_02 : ~halts (TM_from_str "1RB---_0LC0RE_0LF0RD_1LA0LB_1LC0RG_1RA1LE_1LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0RF0LD_1RA0RB_1RC0LG_1LA1RE_1RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17745_03 : ~halts (TM_from_str "1RB---_0LC0RE_1LB1RD_1LE1LA_0RF0LD_0RG1LA_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RB1LD_1RE1RA_0LF0RD_0LG1RA_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G B C [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17745_04 : ~halts (TM_from_str "1RB---_0LC0RE_1LF1RD_0LB1RD_1RC0LG_0LA1LG_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_1RF1LD_0RB1LD_1LC0RG_0RA1RG_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17745_05 : ~halts (TM_from_str "1RB---_0LC0RG_0LF0RD_0RE0LA_1LB1LA_1LG0LC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RF0LD_0LE0RA_1RB1RA_1RG0RC_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17745_06 : ~halts (TM_from_str "1RB---_0LC0RG_0LF1RD_0RE1LG_1LC1RD_1RA1LG_0LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_0RF1LD_0LE1RG_1RC1LD_1LA1RG_0RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17745_07 : ~halts (TM_from_str "1RB---_0LC1LD_0RG0LD_0LE0RF_1LF1LB_1LA1RC_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RD_0LG0RD_0RE0LF_1RF1RB_1RA1LC_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17745_08 : ~halts (TM_from_str "1RB---_0LC1LF_1LD0RD_1RE0LG_1LE1RB_1RB0LC_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1RD0LD_1LE0RG_1RE1LB_1LB0RC_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17745_09 : ~halts (TM_from_str "1RB---_0LC1LF_1LF0RD_1LE0RF_0LF0LA_1LG0RB_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RF_1RF0LD_1RE0LF_0RF0RA_1RG0LB_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D F G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17745_10 : ~halts (TM_from_str "1RB---_0LC1RC_1LE0RD_0LE1LF_1RF1LE_1LG0LD_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_1RE0LD_0RE1RF_1LF1RE_1RG0RD_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17745_11 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1RD_0RB1LE_1LF0LA_0RG0LD_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RD1LD_0LB1RE_1RF0RA_0LG0RD_0LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D E [0] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17745_12 : ~halts (TM_from_str "1RB---_0LC1RF_1LE1LD_1LB0RB_0RB1LG_0RD0LG_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LF_1RE1RD_1RB0LB_0LB1RG_0LD0RG_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17745_13 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RC_1LE0RB_1LB1LF_0LE0LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1RD1LC_1RE0LB_1RB1RF_0RE0RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17745_14 : ~halts (TM_from_str "1RB---_0RC0LA_1LD1RC_1LE0RG_1RB1LF_0LE0LG_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RA_1RD1LC_1RE0LG_1LB1RF_0RE0RG_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
