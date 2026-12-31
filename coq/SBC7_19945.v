(* SBC7_19945.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19945) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_19945_00 : ~halts (TM_from_str "1RB1LG_0RC---_1LB0RD_0RE0RF_1LE0LF_0LA0LF_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RB0LD_0LE0LF_1RE0RF_0RA0RF_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19945_01 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RB_1RD0RE_1RF1RA_0LA0RG_0LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19945_02 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RD_0LE1RF_1RB1LC_0RA0LG_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LD_0RE1LF_1LB1RC_0LA0RG_0LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=101 d1=111 d1a=11 *)
Lemma sbc7_19945_03 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RE_0RE0LC_1LF1RE_0LA1LD_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LE_0LE0RC_1RF1LE_0RA1RD_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C A [1] [0] [1;1] [0] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=101 d1=111 d1a=11 *)
Lemma sbc7_19945_04 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RE_0RE0LC_1LF1RE_0LA1LD_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LE_0LE0RC_1RF1LE_0RA1RD_0RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C A [1] [0] [1;1] [0] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=101 d1=111 d1a=11 *)
Lemma sbc7_19945_05 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RE_0RE1RA_1LF1RE_0LA1LD_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LE_0LE1LA_1RF1LE_0RA1RD_0RB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C A [1] [0] [1;1] [0] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19945_06 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RE_1RC1RA_1RF0LC_1RC0RB_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19945_07 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RF_0RE0LF_1LF0LD_0LA1RB_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LF_0LE0RF_1RF0RD_0RA1LB_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19945_08 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RF_1RE0LF_0RG1LF_0LA0RE_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LF_1LE0RF_0LG1RF_0RA0LE_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=111 *)
Lemma sbc7_19945_09 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RC_1LE0LA_0LD0LF_1LB0RB_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC---_1RD1LC_1RE0RA_0RD0RF_1RB0LB_0LF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C D A [1] [0] [1;1] [0] [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19945_10 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LC0LG_0RF0RF_1RC0RB_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19945_11 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0LC1RA_0RF0LC_1RC0RB_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19945_12 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0RC1RA_0RF0LC_1RC0RB_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19945_13 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0RC1RA_0RF0LC_1RC0RD_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19945_14 : ~halts (TM_from_str "1RB1LG_0RC---_1LD1RE_0RC1RA_0RF0RF_1RC0RD_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
