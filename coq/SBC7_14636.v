(* SBC7_14636.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14636) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14636_00 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RD1RC_1LD1LB_1LB1LF_1LG0RB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_0LD1LC_1RD1RB_1RB1RF_1RG0LB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14636_01 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RD1RC_1LD1LB_1LB1LF_1LG0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_0LD1LC_1RD1RB_1RB1RF_1RG0LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14636_02 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RD1RC_1LD1LB_1LB1LF_1LG0RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RE_0LD1LC_1RD1RB_1RB1RF_1RG0LB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14636_03 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RF0RD_0LB---_1RC1LF_1LG0LE_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14636_04 : ~halts (TM_from_str "1RB0RC_1LA0LE_0RG0LD_1LB0RC_0RD1RF_0RG---_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14636_05 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RA1RD_0RB0LA_---1LF_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14636_06 : ~halts (TM_from_str "1RB0RC_1LA0LE_1RA1RD_0RB0LA_1RF1LE_---1RG_1RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14636_07 : ~halts (TM_from_str "1RB0RC_1LA0LF_0LG1LD_0LE0LE_1LB1LC_---0RG_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_0RG1RD_0RE0RE_1RB1RC_---0LG_1LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14636_08 : ~halts (TM_from_str "1RB0RC_1LA0LF_0RB0RD_1RE0LB_1RC1RC_1RG1LF_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14636_09 : ~halts (TM_from_str "1RB0RC_1LA0LF_0RD0LD_1LE1RF_1LA1LG_0RE1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14636_10 : ~halts (TM_from_str "1RB0RC_1LA0LF_1LD1RC_---1LE_1LB1RA_1LB1LG_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_1RD1LC_---1RE_1RB1LA_1RB1RG_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14636_11 : ~halts (TM_from_str "1RB0RC_1LA0LF_1LG0LD_0RE---_1RF1LC_0RC0LG_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RA0RF_1RG0RD_0LE---_1LF1RC_0LC0RG_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14636_12 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RA0RD_0RE1RA_0LB---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14636_13 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RA1RD_1RE0LA_0LB---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14636_14 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RA1RD_1RE0LA_0LF---_0LG1LF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
