(* SBC7_13744.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13744) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13744_00 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1LA_1LE0RG_0LF0LC_0RG1LD_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0LD1RA_1RE0LG_0RF0RC_0LG1RD_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13744_01 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1LA_1LE0RG_0LF0LC_1RC1LD_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0LD1RA_1RE0LG_0RF0RC_1LC1RD_0RB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G D C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13744_02 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1LA_1LE0RG_0LF0LC_1RC1LD_0LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0LD1RA_1RE0LG_0RF0RC_1LC1RD_0RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D F E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13744_03 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1RB_1LE1LF_0LA1RG_1RE0RF_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C D [0] [1] [1;0;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13744_04 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0LG_0RF0LE_1RC0LB_0LA0RB_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13744_05 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0LG_0RF1LE_0LD1RA_0LA0RB_1RD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13744_06 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0LG_1RF1LE_0LF1LB_1RC0LG_0LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA0RG_1LF1RE_0RF1RB_1LC0RG_0RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13744_07 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RD_0RG0LE_1LF1RC_1RF1RD_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13744_08 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0RD_1LE1LB_0LF0LG_0RG1RF_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA0LD_1RE1RB_0RF0RG_0LG1LF_0RA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13744_09 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1LF_1RE0LE_1RC0LF_1RC0RG_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13744_10 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1LG_1RB1LE_0LF0LB_1RC0LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA1RG_1LB1RE_0RF0RB_1LC0RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13744_11 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1LG_1RF1LE_0LF0LB_1RC0LG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RA1RG_1LF1RE_0RF0RB_1LC0RG_0RD0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13744_12 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1RF_0LE1RD_1RA1LF_0RG0LD_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13744_13 : ~halts (TM_from_str "1RB0LD_1RC---_1LC1RD_0LF1LE_0RE0LF_0RA1LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RC1LD_0RF1RE_0LE0RF_0LA1RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13744_14 : ~halts (TM_from_str "1RB0LD_1RC---_1LC1RD_0LF1LE_0RG0LF_0RA1LG_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RC1LD_0RF1RE_0LG0RF_0LA1RG_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
