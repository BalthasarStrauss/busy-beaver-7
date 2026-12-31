(* SBC7_13641.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13641) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13641_00 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RG_0RE1RF_1LF0LD_0LA0RB_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13641_01 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RG_1LE0RC_0LF0LC_0LG0LG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LG_1RE0LC_0RF0RC_0RG0RG_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13641_02 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RG_1LE0RC_0LF0LC_0LG0RE_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LG_1RE0LC_0RF0RC_0RG0LE_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13641_03 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RG_1LE0RC_0LF0LC_0LG1RB_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LG_1RE0LC_0RF0RC_0RG1LB_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13641_04 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RG_1LE0RC_0LF0LC_1RE0LG_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LG_1RE0LC_0RF0RC_1LE0RG_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13641_05 : ~halts (TM_from_str "1RB0LD_0RC---_1LD1RG_1LE1LB_0LF0RA_1RB1LD_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC---_1RD1LG_1RE1RB_0RF0LA_1LB1RD_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [0;1] [1] [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13641_06 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0LB_0RE0LD_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_13641_07 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0LB_0RE1RF_1LF1RG_0LA0RB_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0;1;0] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_13641_08 : ~halts (TM_from_str "1RB0LD_0RC---_1RD0RC_1LE1RG_1RC1LF_0LD1LG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13641_09 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RA_0RE0RC_1RF0LG_0LE1RC_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_13641_10 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RD_0RE1RF_1LF1RG_0LA0RB_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D G [0] [1] [0;1;0;0] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13641_11 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RE_0LE1LD_0RG1LF_0RD1RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13641_12 : ~halts (TM_from_str "1RB0LD_0RC---_1RD1RE_0LE1RG_0RF1LD_0LA0RB_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13641_13 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0LF_0LE1LF_1RB1LC_0RG---_0RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0RF_0RE1RF_1LB1RC_0LG---_0LD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13641_14 : ~halts (TM_from_str "1RB0LD_0RC0LA_1LD0LF_0LE1RB_1RB1LC_0RG---_1LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0RA_1RD0RF_0RE1LB_1LB1RC_0LG---_1RF0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
