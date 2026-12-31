(* SBC7_13745.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13745) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13745_00 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RA_1RE1LD_0LG1RF_0RE0LA_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=110101 d1a=11 *)
Lemma sbc7_13745_01 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RG_0LG1LE_1LF0RF_1RC0LD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;1;0;1;0;1] [1;1;0;1;1;0] [1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13745_02 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RC_1LF1RE_0RC1LA_0RD0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LC_1RF1LE_0LC1RA_0LD0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13745_03 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RC_1LF1RE_0RC1LA_1RD0LG_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LC_1RF1LE_0LC1RA_1LD0RG_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_13745_04 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LA_1RE0RA_1RF1LF_1LG0LC_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0RA_1LE0LA_1LF1RF_1RG0RC_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_13745_05 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LA_1RE0RA_1RF1LF_1LG0LC_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0RA_1LE0LA_1LF1RF_1RG0RC_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_13745_06 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LA_1RE0RA_1RF1LF_1LG0LC_1RE0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0RA_1LE0LA_1LF1RF_1RG0RC_1LE0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_13745_07 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LA_1RE0RA_1RF1LF_1LG0LC_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0RA_1LE0LA_1LF1RF_1RG0RC_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D G C [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13745_08 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13745_09 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LE_1LE1LB_0LA0RF_0RG1LD_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0RE_1RE1RB_0RA0LF_0LG1RD_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13745_10 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LE_1LE1LB_0LA0RF_0RG1LD_0RE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0RE_1RE1RB_0RA0LF_0LG1RD_0LE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13745_11 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0LF_1LE1LB_0LA1LE_0RG0RF_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0RF_1RE1RB_0RA1RE_0LG0LF_0LE0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13745_12 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RB_1LE0RF_0LF0LA_0RB1LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13745_13 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RG_1LE1LB_0LC1LF_0LA1LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LG_1RE1RB_0RC1RF_0RA1RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13745_14 : ~halts (TM_from_str "1RB0LD_1RC---_1RD0RG_1LE1LB_0LC1RF_0LA1LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_1LD0LG_1RE1RB_0RC1LF_0RA1RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
