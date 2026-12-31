(* SBC7_20052.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20052) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20052_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LB1RB_1RB1RC_0RA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B D [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20052_01 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LB1RB_1RB1RC_0RA1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20052_02 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LB1RB_1RB1RC_0RA1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20052_03 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LC1RB_1RA1LA_1RG0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D B A [0] [1] [0] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20052_04 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE0LD_0LC1RB_1RA1LD_1RG0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D B A [0] [1] [0] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20052_05 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RE1LD_1RE---_1LG0LF_0LC1LE_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1LE1RD_1LE---_1RG0RF_0RC1RE_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20052_06 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RF0LD_0LE1RB_1LC---_0RA1RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20052_07 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RF0LD_0LE1RE_1LC---_0RA1RG_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20052_08 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RF1LD_0LE---_0LC1LE_1LG1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1LF1RD_0RE---_0RC1RE_1RG1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [1] [0;1] [1] [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20052_09 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RF1LD_1LE1LG_0LB0LD_1RB1LA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LF_1LF1RD_1RE1RG_0RB0RD_1LB1RA_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20052_10 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LE0LD_0LB0RF_1RE0RF_1LC1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20052_11 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LE0LD_0LB0RF_1RF0RB_1RD1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20052_12 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LF0LD_0LE0LB_0RF---_1RF0RB_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_20052_13 : ~halts (TM_from_str "1RB1RB_1LC0RG_0RE0LD_0LB1RB_---0LF_1RF0RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20052_14 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LD0LC_1LE0LF_0RF0LB_---0LG_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_1RD0RC_1RE0RF_0LF0RB_---0RG_1LA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C F [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
