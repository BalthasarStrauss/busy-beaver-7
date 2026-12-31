(* SBC7_12773.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12773) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_12773_00 : ~halts (TM_from_str "1RB---_0RC0RD_1RD1LF_1RE0RD_1LC1RG_1RC0LE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_12773_01 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_0RE0LG_1RF1LC_0RG1RA_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12773_02 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LD_0LE0RF_1RG0RF_1LC1RB_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12773_03 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0RG_1LE0LD_1LF1LC_0LA0LD_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0RD0LG_1RE0RD_1RF1RC_0RA0RD_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12773_04 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0RG_1LE0LD_1LF1LC_0LA0RE_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_0RD0LG_1RE0RD_1RF1RC_0RA0LE_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12773_05 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0RB_0LE1RA_1LD0LF_1RB0LG_0LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001 d1=011 d1a=01 *)
Lemma sbc7_12773_06 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1RE1LE_0RA1RF_1RC0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B A [0] [1] [0] [1] [0;0;1] [0;1;1] [0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12773_07 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RA_1RC0LE_1LD1RE_1RB0RG_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12773_08 : ~halts (TM_from_str "1RB---_0RC0RF_0LD1RE_0RE1LF_1LA0LG_1LC1LD_0RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_0RD1LE_0LE1RF_1RA0RG_1RC1RD_0LD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_12773_09 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1RF_0LE1RB_1RG0LF_0RG0LC_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0;0] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12773_10 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LC1RA_1LC1RE_1RB0RG_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12773_11 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LC1RF_1LC1RE_1RB0RG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12773_12 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_0LE1RA_1LC1RE_1LG0RG_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12773_13 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RD_0LG0RG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12773_14 : ~halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC1RA_1LC1RD_1LG0LG_0RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
