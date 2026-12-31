(* SBC7_17187.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17187) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17187_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RD_1RG1RA_0RC0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17187_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RD_1RG1RA_0RC0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17187_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RD_1RG1RA_0RC0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17187_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RD_1RG1RA_0RC0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17187_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RD_1RG1RA_0RC0LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17187_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LC1RD_1RG1RA_0RC0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17187_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LE0RA_1LA0LG_0LB1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_1RE0LA_1RA0RG_0RB1RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17187_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LE0RA_1LA0LG_0LD1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_1RE0LA_1RA0RG_0RD1RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17187_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RG0LD_1LE1LE_1LA0LG_0LB1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LG0RD_1RE1RE_1RA0RG_0RB1RC_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17187_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RG1RD_0LE1LD_1RE1RF_0RG0RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17187_10 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LE1LD_1LA0LF_0RF1LG_1RB0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RE1RD_1RA0RF_0LF1RG_1LB0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17187_11 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LE1LD_1LA0LF_0RF1LG_1RB0LC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RE1RD_1RA0RF_0LF1RG_1LB0RC_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17187_12 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LE1LD_1LA0RE_0RF1LG_1RB0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0RE1RD_1RA0LE_0LF1RG_1LB0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_17187_13 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_1LE0RG_1RB1RD_1RC0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_17187_14 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RD1LD_1LE0LB_1RA0RC_---1RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.
