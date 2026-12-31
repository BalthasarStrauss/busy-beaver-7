(* SBC7_19100.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19100) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=111 *)
Lemma sbc7_19100_00 : ~halts (TM_from_str "1RB0RF_1LC---_1LC1LD_1LE1LB_1RA0LG_0RE0LF_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RC1RD_1RE1RB_1LA0RG_0LE0RF_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_19100_01 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1LB_1RE0LG_0RG0RA_1LE0LF_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RD1RB_1LE0RG_0LG0LA_1RE0RF_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19100_02 : ~halts (TM_from_str "1RB0RF_1LC---_1LD1LC_1RE0LE_0LC1LF_0RG1RA_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RD1RC_1LE0RE_0RC1RF_0LG1LA_1LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_19100_03 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0RD_1RA0LC_1LD0LC_0RD0RG_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_19100_04 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1LD_1LE1LB_1RA0LG_0RE0LF_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE1RD_1RE1RB_1LA0RG_0LE0RF_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=1 *)
Lemma sbc7_19100_05 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1LD_1LE1LB_1RA0LG_0RE1RA_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE1RD_1RE1RB_1LA0RG_0LE1LA_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B G [1] [1] [0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19100_06 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1RD_1LE1LD_1RA0LG_0RE0LF_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE1LD_1RE1RD_1LA0RG_0LE0RF_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19100_07 : ~halts (TM_from_str "1RB0RF_1LC---_1LE1RD_1LE1LD_1RA0LG_0RE1RA_0LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1RE1LD_1RE1RD_1LA0RG_0LE1LA_0RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19100_08 : ~halts (TM_from_str "1RB0RF_1LC---_1LF1RD_1RG0LE_0RC0LE_0LD0RG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19100_09 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_0LE0LB_1LC1RG_1RE1LD_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19100_10 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_1LE1LD_1RA0LG_0RC0LF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LA1RD_1RE1RD_1LA0RG_0LC0RF_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19100_11 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_1LE1LD_1RA0LG_0RE0LF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LA1RD_1RE1RD_1LA0RG_0LE0RF_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19100_12 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_1LE1LF_1RA0LG_0RC0LF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LA1RD_1RE1RF_1LA0RG_0LC0RF_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19100_13 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_1LE1LF_1RA0LG_0RC1RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LA1RD_1RE1RF_1LA0RG_0LC1LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19100_14 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1RD_1LE1LD_1RA0LG_0RC1RA_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC---_1LA1LD_1RE1RD_1LA0RG_0LC1LA_0RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
