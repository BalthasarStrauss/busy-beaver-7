(* SBC7_16280.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16280) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16280_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RA0RD_0RE0RD_1LF0LG_0LB---_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LA0LD_0LE0LD_1RF0RG_0RB---_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16280_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RA1LD_1RE0LD_0LC0RA_0RE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16280_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RA1LD_1RE1LD_0LC0RA_0RE1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16280_03 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RB1LD_1LE---_0LB0LG_1RB1LA_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LB1RD_1RE---_0RB0RG_1LB1RA_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16280_04 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RB1LD_1LE---_0LB0LG_1RB1LC_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LB1RD_1RE---_0RB0RG_1LB1RC_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16280_05 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RB1LD_1LE---_0LB0LG_1RB1LF_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LB1RD_1RE---_0RB0RG_1LB1RF_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16280_06 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RD1LB_---1RE_1RA0LC_0RG0LB_0LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16280_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE0LD_0LC---_0LF0LB_0RA1LG_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LE0RD_0RC---_0RF0RB_0LA1RG_1LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16280_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE0LD_1LC1RG_1LD0RA_0RE---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16280_09 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RE1LD_0RE0RB_0LB0RA_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16280_10 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RF1LD_1LE---_0LB0LG_1RB1LF_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC0LF_1LF1RD_1RE---_0RB0RG_1LB1RF_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16280_11 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RG1LD_1RA1RB_---0RF_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16280_12 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RG1LD_1RA1RB_---0RF_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16280_13 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RG1LD_1RA1RE_---0RF_0RG0LB_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16280_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_1RG1LD_1RA1RE_---0RF_0RG0LF_0LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
