(* SBC7_12835.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12835) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12835_00 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0RE_1RE0LE_0RF0LG_1LG1RB_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12835_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1RG0RG_0LG1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1LG0LG_0RG1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12835_02 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0LA0RD_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0RA0LD_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12835_03 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1LA0RD_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1RA0LD_1RD0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12835_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1LA0RD_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1RA0LD_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_12835_05 : ~halts (TM_from_str "1RB---_0RC1RC_0LD0RC_1LE0RF_0RF1LC_1RG0LF_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LC_0RD0LC_1RE0LF_0LF1RC_1LG0RF_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12835_06 : ~halts (TM_from_str "1RB---_0RC1RD_1LD0RD_0LE0RA_1LA1LF_0LG1RF_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD0LD_0RE0LA_1RA1RF_0RG1LF_1RC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12835_07 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RG_0LE0RF_1RC0LB_0RC0LA_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12835_08 : ~halts (TM_from_str "1RB---_0RC1RD_1LD1RG_1RE1LF_1LD0LB_1LG0LD_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_1RD1LG_1LE1RF_1RD0RB_1RG0RD_0RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12835_09 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LA_1LD0LE_0LF0LG_1LA0RA_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0RA_1RD0RE_0RF0RG_1RA0LA_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12835_10 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RB_0LE1LA_0RG1LF_0LG0RF_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LB_0RE1RA_0LG1RF_0RG0LF_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12835_11 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0RE_1RE1RG_0RF0LG_1LC1LD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12835_12 : ~halts (TM_from_str "1RB---_0RC1RG_1LB0LD_1LE1RB_0LG0LF_1RE1LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B G [0] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12835_13 : ~halts (TM_from_str "1RB---_0RC1RG_1LD0RG_1LE0LF_1LA1RD_1LD0RC_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_12835_14 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LD_0LE0RA_1LF0LE_1RD1LG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RD_0RE0LA_1RF0RE_1LD1RG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
