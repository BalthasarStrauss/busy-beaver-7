(* SBC7_19384.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19384) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=110011 d1=111111 d1a=1 *)
Lemma sbc7_19384_00 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0LF_1RC1LE_1LA1LC_---0LE_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0LG_1RD0RF_1LC1RE_1RA1RC_---0RE_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [0;1] [1] [1;1;0;0;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19384_01 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0LE_1LD0LC_0LD0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19384_02 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0LE_1LD0LC_0LD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19384_03 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0LE_1LD0LC_0LD1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19384_04 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0LE_1LD0LE_0LD0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19384_05 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0LE_1LD0LE_0LD0LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19384_06 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD0RF_0RA0LE_1LD0LE_0LD1RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_19384_07 : ~halts (TM_from_str "1RB1LB_1RC0RG_1LD1RF_1RC0LE_1LC1RC_---1RB_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19384_08 : ~halts (TM_from_str "1RB1LB_1RC1LB_0RD0RB_0LE0LG_1LF0LC_0RA1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RB_0LD0LB_0RE0RG_1RF0RC_0LA1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_19384_09 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LB0RA_---1LE_1LB0LF_0LC0LG_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RD_1RB0LA_---1RE_1RB0RF_0RC0RG_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=1111 *)
Lemma sbc7_19384_10 : ~halts (TM_from_str "1RB1LB_1RC1LD_1LB0RA_---1LE_1LB0LF_0LC0LG_1LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC1RD_1RB0LA_---1RE_1RB0RF_0RC0RG_1RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [0] [1] [1] [1] [1;0;1;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_19384_11 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD1RF_1LA0LE_1RG1LD_0RB0RE_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_19384_12 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD1RF_1LA0LE_1RG1LD_0RB1RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_19384_13 : ~halts (TM_from_str "1RB1LB_1RC1RB_1LD1RG_1LA0LE_0LE0RF_0LC---_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_19384_14 : ~halts (TM_from_str "1RB1LB_1RC1RB_1RD0LG_0RE0RF_1LF1RC_0LC---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C F [0] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
