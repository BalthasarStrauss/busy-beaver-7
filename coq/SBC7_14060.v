(* SBC7_14060.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14060) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14060_00 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RE_1RA0LC_0LF0RG_0LB1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LE_1LA0RC_0RF0LG_0RB1RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14060_01 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RE_1RA0LC_0LF0RG_0LB1LG_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LE_1LA0RC_0RF0LG_0RB1RG_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14060_02 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RE_1RA0LC_0LF1RB_0LB1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LE_1LA0RC_0RF1LB_0RB1RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C A F [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14060_03 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RE_1RA1LD_0RB0RF_0LG0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_14060_04 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_0RB0LA_0LD1RC_1LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C G [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14060_05 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_1RA1LD_0RB0LD_0RB0RG_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14060_06 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RF_1RA1LD_0RG0LD_0RB0RG_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14060_07 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0LD_0RE1RF_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14060_08 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RA_1LE1LB_0LC1LF_0LG1LF_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LA_1RE1RB_0RC1RF_0RG1RF_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14060_09 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RA_1LE1LB_0LC1RF_0LG1LF_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LA_1RE1RB_0RC1LF_0RG1RF_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14060_10 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LA_1LE1RE_0RG0LF_1RB1LE_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14060_11 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LE_0RE1LA_1LF0RG_0LC0LD_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_1LD1RE_0LE1RA_1RF0LG_0RC0RD_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E C F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14060_12 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14060_13 : ~halts (TM_from_str "1RB0LE_1RC0LA_0LD1RE_1LE0RE_0RF0RG_1LC1RB_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14060_14 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD---_1RE0RG_1RF0LG_1LE0RD_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
