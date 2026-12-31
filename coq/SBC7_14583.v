(* SBC7_14583.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14583) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14583_00 : ~halts (TM_from_str "1RB0RB_1RC0RE_0LD---_1RG0LE_0RF1RC_1LC1RD_0RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14583_01 : ~halts (TM_from_str "1RB0RB_1RC0RF_1LD0LE_1RA0LE_1RE1LC_0LG1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14583_02 : ~halts (TM_from_str "1RB0RB_1RC0RG_0RD1LA_1LE1RF_0LF---_1RC0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14583_03 : ~halts (TM_from_str "1RB0RB_1RC0RG_1RD0LF_1RE0RA_1LC0RA_1LC0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14583_04 : ~halts (TM_from_str "1RB0RB_1RC0RG_1RD0LG_0RE1LA_1LF1RC_0LC---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14583_05 : ~halts (TM_from_str "1RB0RB_1RC1LC_0RD0RA_1RE0LD_0LF---_1LG0LF_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14583_06 : ~halts (TM_from_str "1RB0RB_1RC1LC_0RD0RA_1RE0LD_0LF---_1RA0LG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14583_07 : ~halts (TM_from_str "1RB0RB_1RC1LC_0RD0RA_1RE0LE_0LF---_1LG0LF_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_14583_08 : ~halts (TM_from_str "1RB0RB_1RC1LC_1LA0LD_1RE0LF_1RB0RF_1RG0LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RC_1RA0RD_1LE0RF_1LB0LF_1LG0RE_1LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E A D [1] [1] [1;1;0] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [1;1;0;1;1;0] [1;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14583_09 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_1LE0LF_0LB0RF_0RB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_1RE0RF_0RB0LF_0LB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14583_10 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_1LE0LF_0LB1RD_0RB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_1RE0RF_0RB1LD_0LB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14583_11 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_1LE0LF_0LB1RF_0RB0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_1RE0RF_0RB1LF_0LB0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14583_12 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_1LE0LF_0LB1RG_0RB---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_1RE0RF_0RB1LG_0LB---_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14583_13 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_1LE0LF_0LB1RG_0RB---_0LG0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_1RE0RF_0RB1LG_0LB---_0RG0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14583_14 : ~halts (TM_from_str "1RB0RB_1RC1LD_0RD0LA_1LE0LF_0LB1RG_0RB0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1LC1RD_0LD0RA_1RE0RF_0RB1LG_0LB0RE_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
