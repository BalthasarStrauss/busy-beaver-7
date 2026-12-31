(* SBC7_12838.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12838) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12838_00 : ~halts (TM_from_str "1RB---_1LC0LE_0LD1LC_1RD1RE_1RG0RF_1RE0LG_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12838_01 : ~halts (TM_from_str "1RB---_1LC0LE_0LE0LD_1LC0RA_0RF1RE_1RG0LD_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12838_02 : ~halts (TM_from_str "1RB---_1LC0LE_0LF0RD_1RB1LE_0RB0RG_1RD0LD_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12838_03 : ~halts (TM_from_str "1RB---_1LC0LE_1RE1RD_1LF1LB_0RA0LF_0RD1RG_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [1] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12838_04 : ~halts (TM_from_str "1RB---_1LC0LE_1RG1LD_1LA0LB_1LB0RF_0LB0RG_1LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RE_1LG1RD_1RA0RB_1RB0LF_0RB0LG_1RE1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D E [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12838_05 : ~halts (TM_from_str "1RB---_1LC0LF_0LA0RD_0RE1RD_1LE1LB_1LB1LG_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_0RA0LD_0LE1LD_1RE1RB_1RB1RG_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12838_06 : ~halts (TM_from_str "1RB---_1LC0LF_1LA0LD_1RE1LG_1RB0LF_0LD0RD_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RA0RD_1LE1RG_1LB0RF_0RD0LD_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12838_07 : ~halts (TM_from_str "1RB---_1LC0LF_1LD0LB_0LE0RD_1RF1LC_1RG0LE_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RD0RB_0RE0LD_1LF1RC_1LG0RE_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12838_08 : ~halts (TM_from_str "1RB---_1LC0LF_1LF1RD_0LA0RE_1LC1RE_1LD1LG_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1RF1LD_0RA0LE_1RC1LE_1RD1RG_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0100 d1=1011 d1a=1011 *)
Lemma sbc7_12838_09 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE1RD_1RG1RA_0LG0RD_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B G [0] [1] [1;0] [1] [0;1;0;0] [1;0;1;1] [1;0;1;0] [1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12838_10 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LC_0RE1LG_0LB1RA_0RD0RF_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12838_11 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_0RE1RF_0LB0RA_0RG1RF_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12838_12 : ~halts (TM_from_str "1RB---_1LC0LF_1RE1LD_0LE0LC_1RF1LG_0RG1RA_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE1RD_0RE0RC_1LF1RG_0LG1LA_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12838_13 : ~halts (TM_from_str "1RB---_1LC0LF_1RG1LD_0RE1RE_0RG0LF_1LC1RD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12838_14 : ~halts (TM_from_str "1RB---_1LC0LG_0LA1LD_1LE0LB_0RE0RF_0RG1RF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_0RA1RD_1RE0RB_0LE0LF_0LG1LF_1RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
