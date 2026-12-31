(* SBC7_16617.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16617) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16617_00 : ~halts (TM_from_str "1RB1RB_0LC0RA_1LF0RD_0RE---_1RC0LB_0LG0LB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16617_01 : ~halts (TM_from_str "1RB1RB_0LC0RB_1RE1LD_0LE0RA_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LB_1LE1RD_0RE0LA_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16617_02 : ~halts (TM_from_str "1RB1RB_0LC0RB_1RE1LD_1RC0LE_0RF0LG_1LB0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LB_1LE1RD_1LC0RE_0LF0RG_1RB0LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16617_03 : ~halts (TM_from_str "1RB1RB_0LC0RD_0LE1RD_1LE0RG_1RF0LC_1RA0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16617_04 : ~halts (TM_from_str "1RB1RB_0LC0RD_0LE1RD_1LE1RG_1RF0LC_1RA0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16617_05 : ~halts (TM_from_str "1RB1RB_0LC0RD_0LE1RD_1LE1RG_1RF0LC_1RA0RA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16617_06 : ~halts (TM_from_str "1RB1RB_0LC0RD_1RD0LD_0RE1RG_1LB1RF_0RB0LA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16617_07 : ~halts (TM_from_str "1RB1RB_0LC0RD_1RD1LB_0RE1LG_1RA1RF_0RB0LA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16617_08 : ~halts (TM_from_str "1RB1RB_0LC0RE_0RF0LD_0RE0LF_1LB1RC_1LA0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16617_09 : ~halts (TM_from_str "1RB1RB_0LC0RE_0RF0LD_0RE1RG_1LB1RC_1LA0RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16617_10 : ~halts (TM_from_str "1RB1RB_0LC0RE_1LA1LD_1LE---_1RF0LB_1LG0RF_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LE_1RA1RD_1RE---_1LF0RB_1RG0LF_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_16617_11 : ~halts (TM_from_str "1RB1RB_0LC0RE_1LA1LD_1LE---_1RF0LB_1LG0RF_0LC1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LE_1RA1RD_1RE---_1LF0RB_1RG0LF_0RC1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B D [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16617_12 : ~halts (TM_from_str "1RB1RB_0LC0RE_1RE0LD_0RB1LG_0RF---_1RA1RD_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16617_13 : ~halts (TM_from_str "1RB1RB_0LC0RE_1RE1LD_1LB1LC_0RD0LF_0LG0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LE_1LE1RD_1RB1RC_0LD0RF_0RG0LC_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16617_14 : ~halts (TM_from_str "1RB1RB_0LC0RF_0LF0RD_0RE0LB_1LC0LG_1RD1LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0RC0LF_0RF0LD_0LE0RB_1RC0RG_1LD1RE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.
