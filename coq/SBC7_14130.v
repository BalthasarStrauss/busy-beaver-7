(* SBC7_14130.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14130) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14130_00 : ~halts (TM_from_str "1RB0LF_0LC1LA_0LA0RD_1RE0LC_1LF1RB_1LD1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0RA0LD_1LE0RC_1RF1LB_1RD1RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14130_01 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RD0RB_0RE0RA_1LA1RG_0LG---_1RC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G A [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14130_02 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RE0LD_0RE0RG_1LA1RF_1RC0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14130_03 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RE0LD_1LE---_1RF0LG_1LC0RB_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_0LE0RD_1RE---_1LF0RG_1RC0LB_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14130_04 : ~halts (TM_from_str "1RB0LF_0LC1LA_0RE0RD_0RC---_1LA1RF_1RG0LG_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14130_05 : ~halts (TM_from_str "1RB0LF_0LC1LA_1LA0LD_0LE0RF_1RF1LB_0RG---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_1RA0RD_0RE0LF_1LF1RB_0LG---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14130_06 : ~halts (TM_from_str "1RB0LF_0LC1LA_1LE0RD_1RC1LB_0LA1RB_1LG---_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RA_1RE0LD_1LC1RB_0RA1LB_1RG---_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14130_07 : ~halts (TM_from_str "1RB0LF_0LC1LB_0LA0RD_1RE0RB_1LA0RG_1LD---_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0RA0LD_1LE0LB_1RA0LG_1RD---_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14130_08 : ~halts (TM_from_str "1RB0LF_0LC1LB_0LA0RD_1RE1LB_1LA0RD_1LG---_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0RA0LD_1LE1RB_1RA0LD_1RG---_1LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14130_09 : ~halts (TM_from_str "1RB0LF_0LC1LB_0LA0RD_1RE1LB_1LA0RD_1LG---_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0RA0LD_1LE1RB_1RA0LD_1RG---_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_14130_10 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RA0LD_1LE---_1RF0LG_1RC0RF_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LA0RD_1RE---_1LF0RG_1LC0LF_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14130_11 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD0RB_1RE0LG_1LA0RB_1LD---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LD0LB_1LE0RG_1RA0LB_1RD---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14130_12 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD0RD_1RE0LG_1LA0RB_1LD---_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LD0LD_1LE0RG_1RA0LB_1RD---_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14130_13 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD0RD_1RE0LG_1LA0RB_1LD---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LD0LD_1LE0RG_1RA0LB_1RD---_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14130_14 : ~halts (TM_from_str "1RB0LF_0LC1LB_0RD0RD_1RE0LG_1LA0RB_1LD---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RB_0LD0LD_1LE0RG_1RA0LB_1RD---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
