(* SBC7_12657.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12657) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12657_00 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RB_1LE0RD_0LB1RD_0LG0LA_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LB_1RE0LD_0RB1LD_0RG0RA_1RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12657_01 : ~halts (TM_from_str "1RB---_0RC1LG_0LD1LA_1RE0LG_1LE0LF_1RB1LC_0LF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_0RD1RA_1LE0RG_1RE0RF_1LB1RC_0RF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12657_02 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0LF_0LE1RD_1LB1LC_0RA0LD_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD0RF_0RE1LD_1RB1RC_0LA0RD_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=010001 d1=010010 d1a=- *)
Lemma sbc7_12657_03 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RF_0LE1RG_0LF0LC_1RG0RA_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [1] [0;0;1] [1] [0;1;0;0;0;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12657_04 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RB_0LE0LE_1LF1LC_0LA1RD_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LB_0RE0RE_1RF1RC_0RA1LD_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12657_05 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RE_0LE0LG_0RF1LD_0LA0RB_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_12657_06 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LG_0LE1RD_1RB1LF_1LB1RC_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RG_0RE1LD_1LB1RF_1RB1LC_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_12657_07 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1LD_0RE0LB_1RF1RA_1LB0RB_0LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12657_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LC0RD_0LE1LE_1LF0LC_0LG0LE_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC0LD_0RE1RE_1RF0RC_0RG0RE_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12657_09 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LD0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RD0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12657_10 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LG0LG_0RB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RG0RG_0LB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12657_11 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LC_0LE1RG_0RA1LF_0LA1LG_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [0;1] [1] [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12657_12 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LG_0LE0LA_1LF0RD_0LG1LD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD0RG_0RE0RA_1RF0LD_0RG1RD_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12657_13 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LG_0LE0RA_1RG1RF_1LC0LC_0LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RG_0RE0LA_1LG1LF_1RC0RC_0RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_12657_14 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RC_0LE0RE_1RG1RF_1LF1LC_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_0RD0LC_0RE0LE_1LG1LF_1RF1RC_0LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
