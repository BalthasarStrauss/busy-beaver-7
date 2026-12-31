(* SBC7_14335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14335_00 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RA_0RE0RE_1LE0LF_0LA1RD_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LA_0LE0LE_1RE0RF_0RA1LD_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14335_01 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RA_1LC0RE_1LE0LF_0LA1RD_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LA_1RC0LE_1RE0RF_0RA1LD_1RF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14335_02 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RA_1LE0LA_0LD0LF_0LA0LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LA_1RE0RA_0RD0RF_0RA0RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14335_03 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RB_1LE1RA_0LF0LF_0LA1RF_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14335_04 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RB_1LE1RA_0LF1RF_0LA0RE_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14335_05 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RE_1LD1LE_0RF0LA_1RD1LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LE_1RD1RE_0LF0RA_1LD1RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14335_06 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RE_1LE1RC_0LF0RB_0LA0RF_0RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14335_07 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LD1LE_0LA1LC_1RB0LF_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LF_1RD1RE_0RA1RC_1LB0RF_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14335_08 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LD1LE_0LA1LE_0RC0LA_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LF_1RD1RE_0RA1RE_0LC0RA_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14335_09 : ~halts (TM_from_str "1RB0LG_0RC---_0RD0RF_1LD1LE_0LA1LE_1RB0LA_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD0LF_1RD1RE_0RA1RE_1LB0RA_1RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14335_10 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RD_1LE1RA_0LF0RE_0LA0RB_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [0] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1111 d1a=1111 *)
Lemma sbc7_14335_11 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RE_0RE0RF_1LE0LF_0LA0LF_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LE_0LE0LF_1RE0RF_0RA0RF_1LE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [0;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_14335_12 : ~halts (TM_from_str "1RB0LG_0RC---_1LB1RD_1LD0LE_0LF0RG_0LA1LE_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RB1LD_1RD0RE_0RF0LG_0RA1RE_0LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F A [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14335_13 : ~halts (TM_from_str "1RB0LG_0RC---_1LC1LD_1RC1LE_0LA1RF_0LG0RE_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RC1RD_1LC1RE_0RA1LF_0RG0LE_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_14335_14 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RA_0RE0RC_1LF1RD_0LA0LF_1LF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LA_0LE0LC_1RF1LD_0RA0RF_1RF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.
