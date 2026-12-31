(* SBC7_17138.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17138) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17138_00 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LG1LA_1RE0RB_1LA0LA_0RE1LE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17138_01 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RB1LA_1RE---_1LA0LA_0RG1LE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17138_02 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RB1LA_1RE---_1LA0RG_0RG1LG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17138_03 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RB1LA_1RE---_1LE0LA_0RG1LE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17138_04 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RB1LA_1RE---_1LE0LA_0RG1RE_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17138_05 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RD1LA_1RE---_1LA0LA_0RG1LG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17138_06 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RD1LA_1RE---_1LA0RG_0LG1LG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17138_07 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RG1LD_1LE0LB_1RA0RC_0RE0RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17138_08 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LB_1LA0RG_1RD---_0RD1LF_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0RD1RB_1RA0LG_1LD---_0LD1RF_1RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_17138_09 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LD_1RE1LB_0RF0LF_0RA0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [0] [0;1;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17138_10 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RD0RB_1LA0RG_1LD1RC_0RE0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17138_11 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RD0RB_1LA1RG_1LD1RC_0RE0LF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17138_12 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RE0LD_1LA---_1LD1RG_---0LG_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LE0RD_1RA---_1RD1LG_---0RG_0LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17138_13 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RE0LD_1LA---_1LD1RG_0RE0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LE0RD_1RA---_1RD1LG_0LE0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17138_14 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RE0LD_1LA---_1LF1RG_1LA0LG_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LE0RD_1RA---_1RF1LG_1RA0RG_0LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
