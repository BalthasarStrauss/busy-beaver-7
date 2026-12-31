(* SBC7_13086.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13086) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13086_00 : ~halts (TM_from_str "1RB---_1LC0RF_0LA1LD_0LE1LG_1LF0LC_0RB1LA_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RA1RD_0RE1RG_1RF0RC_0LB1RA_0RB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13086_01 : ~halts (TM_from_str "1RB---_1LC0RF_0LC0LD_1LE1RC_1RB0LG_1RB0RA_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RC0RD_1RE1LC_1LB0RG_1LB0LA_1RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F E D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13086_02 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LB_1LE0RF_1RE1RA_1LC0RG_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_13086_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1LE0LG_0LF0LB_1RE0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RD0RC_1RE0RG_0RF0RB_1LE0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13086_04 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA0LE_0RG0LB_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13086_05 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA0LE_0RG0LD_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13086_06 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0LC_1RE0LE_0RA0LE_0RG0LG_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13086_07 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0RD_1LA0LC_0RD1LF_0LG0RC_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RE0LD_1RA0RC_0LD1RF_0RG0LC_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13086_08 : ~halts (TM_from_str "1RB---_1LC0RF_0RA1LD_1RE0LA_0LG0LF_0LC1LE_1RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0LA1RD_1LE0RA_0RG0RF_0RC1RE_1LG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [1] [0;1] [1] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13086_09 : ~halts (TM_from_str "1RB---_1LC0RF_0RD0LC_0LB1LE_1RB0RG_1RE1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13086_10 : ~halts (TM_from_str "1RB---_1LC0RF_1LA1LD_1LE1LD_0LB1LG_1RB1RE_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RA1RD_1RE1RD_0RB1RG_1LB1LE_1LG0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13086_11 : ~halts (TM_from_str "1RB---_1LC0RF_1LB0LD_1LE0LG_0RF0LA_0RB0LG_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RB0RD_1RE0RG_0LF0RA_0LB0RG_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13086_12 : ~halts (TM_from_str "1RB---_1LC0RF_1LB0LD_1LE0LG_1RB0LA_0RB1LA_0RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_1RB0RD_1RE0RG_1LB0RA_0LB1RA_0LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13086_13 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE0LC_1RB0RE_0RG1RE_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13086_14 : ~halts (TM_from_str "1RB---_1LC0RF_1LD0LC_1RE1LG_0LC0RA_0RE0LC_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
