(* SBC7_12765.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12765) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12765_00 : ~halts (TM_from_str "1RB---_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RG1RE_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12765_01 : ~halts (TM_from_str "1RB---_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RG1RE_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12765_02 : ~halts (TM_from_str "1RB---_0LC0RF_0RF1RD_1LE0RF_1RG1LC_0RG0LD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12765_03 : ~halts (TM_from_str "1RB---_0LC0RF_0RF1RD_1LE0RF_1RG1LC_0RG0LF_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12765_04 : ~halts (TM_from_str "1RB---_0LC0RF_1LA0LD_0LE0LA_0RC1LF_1LG0RG_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_1RA0RD_0RE0RA_0LC1RF_1RG0LG_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12765_05 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RE0LC_0LD1RA_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12765_06 : ~halts (TM_from_str "1RB---_0LC0RF_1LD1RC_1RE0LC_1RB1RA_1RB1RG_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12765_07 : ~halts (TM_from_str "1RB---_0LC0RF_1RE0RD_1LC1LB_1RD0LE_1RD1RG_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12765_08 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0RD_0LE---_1LB1RG_0RE0LA_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12765_09 : ~halts (TM_from_str "1RB---_0LC0RF_1RF0RD_0LE0LG_1LC1RG_0RE1LB_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_12765_10 : ~halts (TM_from_str "1RB---_0LC0RG_0LF0RD_0RE1LB_1LB1RF_1RA0LD_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12765_11 : ~halts (TM_from_str "1RB---_0LC0RG_0RG1RD_1LE1RC_1RF0LD_1LC0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12765_12 : ~halts (TM_from_str "1RB---_0LC0RG_1LD0RD_0RE0LG_1RF1LA_1LF1LG_1LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RD0LD_0LE0RG_1LF1RA_1RF1RG_1RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12765_13 : ~halts (TM_from_str "1RB---_0LC0RG_1LE0RD_1LB0LB_1RF0LF_1LC0RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1RE0LD_1RB0RB_1LF0RF_1RC0LG_1LB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat G E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12765_14 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE1LD_1RF0LG_1RA0RG_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
