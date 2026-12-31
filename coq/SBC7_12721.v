(* SBC7_12721.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12721) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12721_00 : ~halts (TM_from_str "1RB---_1LC0LE_0RD0LD_1LE0RF_1RF1RG_0LD0RA_0RB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12721_01 : ~halts (TM_from_str "1RB---_1LC0LE_1RD0LB_1LF0RA_0LC1RC_1RG0RF_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12721_02 : ~halts (TM_from_str "1RB---_1LC0LE_1RE0LD_1LB0LB_0LC1RF_0RG0LE_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LE0RD_1RB0RB_0RC1LF_0LG0RE_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12721_03 : ~halts (TM_from_str "1RB---_1LC0LE_1RF1RD_0RG1LB_0RF1RD_0LB0RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_12721_04 : ~halts (TM_from_str "1RB---_1LC0LF_1LD0LB_0RE1RB_1RF1RE_0LD0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G E [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12721_05 : ~halts (TM_from_str "1RB---_1LC0LF_1RA0LD_0RE0LG_0LC0RA_1RD0RF_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12721_06 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LD_0RE0LG_0LF0RA_1RA0RC_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12721_07 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LD_1RE0LE_1RB0LG_0RA0RC_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12721_08 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0RD_0RE1RD_1LE1LB_1LB1LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LD0LD_0LE1LD_1RE1RB_1RB1RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12721_09 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LC1LF_1RD1RA_0RC1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12721_10 : ~halts (TM_from_str "1RB---_1LC0LF_1RF1RD_0LB0RE_1LF1LA_0LG0RA_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LF1LD_0RB0LE_1RF1RA_0RG0LA_1RE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12721_11 : ~halts (TM_from_str "1RB---_1LC0LF_1RG1LD_0RE1RB_0RG0LF_1LC1RD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12721_12 : ~halts (TM_from_str "1RB---_1LC0LG_0LA1LD_0LE0LB_0RF0RD_0RB1LF_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RA1RD_0RE0RB_0LF0LD_0LB1RF_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12721_13 : ~halts (TM_from_str "1RB---_1LC0LG_0LD0RC_1RE1LF_0RB0LC_0LE0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RD0LC_1LE1RF_0LB0RC_0RE0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F C [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12721_14 : ~halts (TM_from_str "1RB---_1LC0LG_1RB1LD_1LE0LC_1LF0RB_1RE0LA_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LB1RD_1RE0RC_1RF0LB_1LE0RA_0LF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
