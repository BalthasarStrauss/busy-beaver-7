(* SBC7_13312.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13312) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13312_00 : ~halts (TM_from_str "1RB0LB_1LC---_0LE0RD_1RF1LB_1RE1RF_0RA0RG_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13312_01 : ~halts (TM_from_str "1RB0LB_1LC---_0LE1LD_0LE1RF_1RF1LG_0RG1LA_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RE1RD_0RE1LF_1LF1RG_0LG1RA_1RC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13312_02 : ~halts (TM_from_str "1RB0LB_1LC---_0LE1LD_0RA0RG_0LF0RB_1RF0RD_1RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13312_03 : ~halts (TM_from_str "1RB0LB_1LC---_0LE1LD_0RA0RG_1RF0RB_0RG0RD_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [0] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13312_04 : ~halts (TM_from_str "1RB0LB_1LC---_0LE1LD_0RA0RG_1RF0RB_1RC0RD_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13312_05 : ~halts (TM_from_str "1RB0LB_1LC---_0LE1LD_0RA0RG_1RF0RB_1RF0RD_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13312_06 : ~halts (TM_from_str "1RB0LB_1LC---_0LE1LD_0RA0RG_1RF0RB_1RF0RD_1RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13312_07 : ~halts (TM_from_str "1RB0LB_1LC---_0LE1RD_0RF1LA_1RD1LF_1LG0RC_0LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0RE1LD_0LF1RA_1LD1RF_1RG0LC_0RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13312_08 : ~halts (TM_from_str "1RB0LB_1LC---_0RD1LC_0LE1LD_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_13312_09 : ~halts (TM_from_str "1RB0LB_1LC---_0RF0LD_1LE0LA_1LC0RG_1RE1RE_0RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_0LF0RD_1RE0RA_1RC0LG_1LE1LE_0LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C D [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13312_10 : ~halts (TM_from_str "1RB0LB_1LC---_0RF1RD_0LE1LD_1RE1RF_0RA0RG_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13312_11 : ~halts (TM_from_str "1RB0LB_1LC---_0RF1RD_0LE1LD_1RE1RF_0RA0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_13312_12 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG0LG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG0RG_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A B [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_13312_13 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG1LC_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG1RC_0LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A B [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_13312_14 : ~halts (TM_from_str "1RB0LB_1LC---_1LD0LB_0LE0LA_1RD0RF_1RG1LG_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC---_1RD0RB_0RE0RA_1LD0LF_1LG1RG_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A B [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.
