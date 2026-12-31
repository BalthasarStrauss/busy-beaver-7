(* SBC7_12967.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12967) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12967_00 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LE_0LB0LG_1RB1LA_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RE_0RB0RG_1LB1RA_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12967_01 : ~halts (TM_from_str "1RB---_1LC0RF_1LC0LD_1LE0LG_0RF0LA_0RB1LA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RC0RD_1RE0RG_0LF0RA_0LB1RA_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=001100 d1a=- *)
Lemma sbc7_12967_02 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LB_0RE0LG_0RA1LA_1RD0RF_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RD0RB_0LE0RG_0LA1RA_1LD0LF_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;0;1;1;0;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12967_03 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE0LC_1RB0RA_1RG0RE_1RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12967_04 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE1RG_0LC0RA_0RE0RD_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12967_05 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE1RG_0LC0RA_0RE1LD_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12967_06 : ~halts (TM_from_str "1RB---_1LC0RF_1LE0LD_0LC0LE_0RF0LG_0RG1LA_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RE0RD_0RC0RE_0LF0RG_0LG1RA_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12967_07 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE0RA_1LC0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE0LA_1RC0RG_1LB0LF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12967_08 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_0RF0LG_0RG1RF_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_0LF0RG_0LG1LF_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G G D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12967_09 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_1LA0LG_1RB1RC_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_1RA0RG_1LB1LC_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12967_10 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_1RD0LG_0RG1RF_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_1LD0RG_0LG1LF_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G G D [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_12967_11 : ~halts (TM_from_str "1RB---_1LC0RF_1RB0LD_1LE1LB_1RD0LG_1RG1RC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1LB0RD_1RE1RB_1LD0RG_1LG1LC_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12967_12 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_1LE0RA_1RD0RF_0RG0LB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_12967_13 : ~halts (TM_from_str "1RB---_1LC0RF_1RC0LD_1LE1LC_1RB1RG_1RE1RA_0LF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12967_14 : ~halts (TM_from_str "1RB---_1LC0RF_1RD0LC_0LE0RA_1RA1LC_0RD1RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
