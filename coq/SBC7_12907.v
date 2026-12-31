(* SBC7_12907.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12907) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12907_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE0LC_1RB0RA_0RG1RE_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12907_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LD_1LE1LA_0RD0LG_0RB1LE_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RD_1RE1RA_0LD0RG_0LB1RE_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12907_02 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0LD_1LC0RA_1RE1RB_1RG0LB_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12907_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0LD_1LC0RA_1RE1RB_1RG0LD_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_12907_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LE1LD_1LE0RA_1RB1LG_1RG1LF_0LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE1RD_1RE0LA_1LB1RG_1LG1RF_0RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12907_05 : ~halts (TM_from_str "1RB---_1LC0RF_1LF1LD_1LE0LG_0LB0LD_1RB1LA_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RF1RD_1RE0RG_0RB0RD_1LB1RA_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12907_06 : ~halts (TM_from_str "1RB---_1LC0RF_1LF1LD_1LE1LG_0LB0LD_1RB1LA_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RF1RD_1RE1RG_0RB0RD_1LB1RA_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12907_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_0RD0LG_1RB1RC_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_0LD0RG_1LB1LC_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_12907_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_0RD0LG_1RG0RA_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_0LD0RG_1LG0LA_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_12907_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_0RD0LG_1RG1RA_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_0LD0RG_1LG1LA_0RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12907_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_1LA0LG_1RB1RF_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_1RA0RG_1LB1LF_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_12907_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_1LC0LG_1RG1RC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_1RC0RG_1LG1LC_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12907_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_1LE1LC_1RF1RE_1RG1RA_1RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12907_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LD1LE_1RB0RG_1RE1RA_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12907_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1RA1LC_0RD0LG_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
