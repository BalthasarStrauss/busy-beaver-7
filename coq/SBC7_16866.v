(* SBC7_16866.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16866) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16866_00 : ~halts (TM_from_str "1RB1RD_1LC0RF_---0LD_1LE0RF_1LF0LG_1RB1LA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_---0RD_1RE0LF_1RF0RG_1LB1RA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_16866_01 : ~halts (TM_from_str "1RB1RD_1LC0RF_---1LD_1RA0LE_1LG0LC_0RD1RE_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16866_02 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE0LD_0LC0LG_1RE0RB_1RA1LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16866_03 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE0LD_0RB0RG_1RF1LC_0RA0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16866_04 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE0LD_1LC0LC_1RE0RB_1RG1LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16866_05 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE0LD_1LC0LD_1RE0RB_1RG1LE_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16866_06 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE0LD_1LC1LG_1RE0RB_1RA1LE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16866_07 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE0LD_1LC1RG_1RE0RB_1RA1LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_16866_08 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE0RA_0RB---_1RF0LF_0RG1LC_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F E D [0] [1] [0;1;0;1] [1] [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16866_09 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RD1LC_---1LE_0LF0LB_1RG0LB_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0LD1RC_---1RE_0RF0RB_1LG0RB_1LE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16866_10 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RD1RC_1LD1LE_---0LF_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_0LD1LC_1RD1RE_---0RF_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16866_11 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LE0LD_0RB1RF_1RC0RF_0RA0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=11 *)
Lemma sbc7_16866_12 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LF1LD_0LE0LC_0LC0RA_1LG1RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RF1RD_0RE0RC_0RC0LA_1RG1LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_16866_13 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LG0LD_0LE---_1LF1LA_0RA0LB_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0LF_1RG0RD_0RE---_1RF1RA_0LA0RB_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16866_14 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA0LB_1RE0RG_0RC0RD_0LA---_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
