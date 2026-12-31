(* SBC7_17125.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17125) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17125_00 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0LG_1RA0RC_0RE0RA_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17125_01 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0RG_1RA0RC_0RE0RA_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17125_02 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE0RG_1RA0RC_0RE0RA_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17125_03 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1LE1RG_1RA0RC_0RE0RA_0LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17125_04 : ~halts (TM_from_str "1RB1RF_0LC---_1RA0LD_0LE1LD_1RC1RE_0LC0RG_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17125_05 : ~halts (TM_from_str "1RB1RF_0LC---_1RA1LD_1LE0LB_1RA0RC_1RG0RA_0LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17125_06 : ~halts (TM_from_str "1RB1RF_0LC---_1RD0LC_1LE0RG_0LC0LF_1RG0RD_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17125_07 : ~halts (TM_from_str "1RB1RF_0LC---_1RD0LD_1LE0RF_1RA0LF_1RC0LG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17125_08 : ~halts (TM_from_str "1RB1RF_0LC---_1RD0LD_1LE0RF_1RA0LF_1RC0LG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17125_09 : ~halts (TM_from_str "1RB1RF_0LC---_1RD1LC_1RA1LE_1RG0LC_1RE0RG_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17125_10 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0LD_1LC1RD_1RG0RF_0LC1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17125_11 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_0LC1LB_0RA0LG_0RG0LD_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17125_12 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_0LE0RA_0RF0LB_1LG0RG_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LE1RD_0RE0LA_0LF0RB_1RG0LG_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17125_13 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_0LE1RA_0RF0LB_1LG0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LE1RD_0RE1LA_0LF0RB_1RG0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17125_14 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_1LE0LG_1RA0RC_0RG0RA_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
