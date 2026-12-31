(* SBC7_13073.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13073) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13073_00 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1LF_0LE1RG_1RA0LC_1RD0RF_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13073_01 : ~halts (TM_from_str "1RB---_0RC0RD_1LD1RE_0LE0RA_1RB0LF_0RG1LF_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=111101 d1=111111 d1a=11 *)
Lemma sbc7_13073_02 : ~halts (TM_from_str "1RB---_0RC0RD_1RD0RE_1LB1LE_1LF0RF_1LG0LA_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1LD0LE_1RB1RE_1RF0LF_1RG0RA_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C G D [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13073_03 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LB_0LE0RF_1RG0RF_1LC1RB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13073_04 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0LA_1LE1LB_1LF0LF_1LG1LC_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0LD0RA_1RE1RB_1RF0RF_1RG1RC_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13073_05 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0LG_1LA0RG_1LF1RC_0LC---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_13073_06 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RE_1LE1LA_0RF0LD_0LG1LF_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LE_1RE1RA_0LF0RD_0RG1RF_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D E [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13073_07 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LG_0LE1RA_1RB1RF_0LC0LB_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13073_08 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RA_1LE1RD_1RC0LD_1RB0RG_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13073_09 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RA_1RC0LE_1LD1RE_1RB1RG_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13073_10 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RE_0RE1LF_1LA0LG_1LC0LG_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0RD1LE_0LE1RF_1RA0RG_1RC0RG_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13073_11 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RG_0RE1LF_1LF0RA_0LG1RE_1RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13073_12 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0LF_1RE1LB_1LC1RA_0LG0RD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B E C [1] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13073_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LB0RD_1LE0RE_0LF0LA_1LG0LE_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RB0LD_1RE0LE_0RF0RA_1RG0RE_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13073_14 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LC1RA_1LC1RE_1RG0RG_0LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
