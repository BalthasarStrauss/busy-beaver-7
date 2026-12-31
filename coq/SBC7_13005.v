(* SBC7_13005.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13005) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13005_00 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB0RG_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13005_01 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0RD_0RE1LF_1LA0LC_1LG0RG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RG0LD_0LE1RF_1RA0RC_1RG0LG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13005_02 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0RD_1LE0LB_1LA0RE_1LC1LG_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RG0LD_1RE0RB_1RA0LE_1RC1RG_0LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13005_03 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RG1RA_0LF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13005_04 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RG1RA_0LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_13005_05 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RG1RA_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13005_06 : ~halts (TM_from_str "1RB---_0LC0RF_0RD1LC_1RA0LE_0LF0LD_1RD0RG_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13005_07 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RE0LC_0LC1RA_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13005_08 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RE0LC_1LG1RA_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13005_09 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RG1LE_0RF1RB_0RG0LC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13005_10 : ~halts (TM_from_str "1RB---_0LC0RF_1RE1LD_0LB0RB_1RA1RC_1LD0RG_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13005_11 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0LD_0RE0LD_1LB1RG_0RE---_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13005_12 : ~halts (TM_from_str "1RB---_0LC0RG_0LD1RC_0RA1RE_1LF1RA_1RD0LG_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13005_13 : ~halts (TM_from_str "1RB---_0LC0RG_1LD0LC_1RE0LG_1LC0RF_1RD0RA_0RC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD0RC_1LE0RG_1RC0LF_1LD0LA_0LC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13005_14 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0RD_1RC1LG_1LA1LF_1LD1LB_1RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RE0LD_1LC1RG_1RA1RF_1RD1RB_1LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.
