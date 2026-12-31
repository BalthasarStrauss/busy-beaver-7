(* SBC7_14032.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14032) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14032_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1RC_1LF1LE_0LG0LD_0RA---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1LC_1RF1RE_0RG0RD_0LA---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14032_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG0LD_1RD1LE_1RB0LF_0RB1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RG0RD_1LD1RE_1LB0RF_0LB1RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14032_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG0LD_1RE0LA_0RF0RB_0LA1RD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14032_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1RC1RE_1RB0LF_0RB1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RG1RD_1LC1LE_1LB0RF_0LB1RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14032_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1RE0RC_1RB0LF_0RB1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RG1RD_1LE0LC_1LB0RF_0LB1RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14032_05 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LG1LD_1RE1RE_1RB0LF_0RB1LA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_1RG1RD_1LE1LE_1LB0RF_0LB1RA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14032_06 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_0RB0LA_0RG1RF_0RG---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14032_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_0RB0LA_1RB1RF_0RG---_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14032_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA1LD_1LC---_0RA1LF_1RG0LB_0RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E F [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14032_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA1LD_1LC---_0RA1LF_1RG0LB_1LG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F E F [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14032_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA1RD_0RF1RE_1LA0LD_1RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14032_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RB1LD_0RE1RG_1LB0RA_0LE1RD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14032_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC0LD_1LE0RG_1RA1RE_1RA0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14032_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_---0LB_0RG1RE_1LF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14032_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RC1RD_1RA1LD_---0LB_0RG1RE_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.
