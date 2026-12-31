(* SBC7_20138.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20138) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_20138_00 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RG_0LE0LF_0RF1LC_0LA0LB_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD0LG_0RE0RF_0LF1RC_0RA0RB_0RE0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F C [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20138_01 : ~halts (TM_from_str "1RB1RD_0RC---_1LD0RG_0RE0RA_1RA0RF_0LF1LG_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20138_02 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1LD_0RE0RA_1RA0RF_0LF1LG_1LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20138_03 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1LF_0RE0RA_1RA0RF_0LF1LG_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20138_04 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1LG_1LE0RA_0LF1RE_1RC1RG_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD1RG_1RE0LA_0RF1LE_1LC1LG_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20138_05 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1LG_1LE0RA_1LF1RE_0RA1LG_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1RD1RG_1RE0LA_1RF1LE_0LA1RG_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20138_06 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RG_0LE0RB_1RF0LF_0RC1LD_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20138_07 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LD_0RE0RG_1LF1RC_0LC1LA_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20138_08 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LG_1LE0RE_1RC0LF_0LA0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20138_09 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0LG_1LE0RF_0LA0LE_1RC0LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20138_10 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RA_0RE0RC_1RF0LG_0LG1RC_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20138_11 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RA_0RE0RC_1RF0LG_1LE1RC_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20138_12 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RB_1LE0RE_1RG0LF_0LA0LF_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20138_13 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RB_1LE0RF_0LA0LE_1RG0LE_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20138_14 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RG_0LE0LG_1LG1LF_1LD1LB_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1LD0LG_0RE0RG_1RG1RF_1RD1RB_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
