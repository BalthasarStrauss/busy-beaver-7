(* SBC7_14188.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14188) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14188_00 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA---_0RE1RG_0LF0RB_0LA1RC_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14188_01 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA---_0RE1RG_0LF0RB_0LA1RC_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14188_02 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA---_0RE1RG_1RF0RB_0LA1RC_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14188_03 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA---_0RE1RG_1RF0RB_0LA1RC_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_14188_04 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0LB_1RE---_0LF0RA_1LG1RF_0RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D A [0] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14188_05 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_1RE1LG_0RF---_1RG1RB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14188_06 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD---_1RE1RG_0LF0RD_1LA1RF_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14188_07 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD---_1RE1RG_1LA0RD_1LA1RE_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14188_08 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD---_1RE1RG_1LA0RD_1LA1RF_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14188_09 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0RD_0LE0RB_0LG1LA_1LC0LD_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0LD_0RE0LB_0RG1RA_1RC0RD_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14188_10 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0RD_0LE0RB_1RB1LA_1LC0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0LD_0RE0LB_1LB1RA_1RC0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14188_11 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0RD_0LE1LF_1RB1LC_0RA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0LD_0RE1RF_1LB1RC_0LA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14188_12 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LD0RG_0LE---_1RB1LA_1LC0LG_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LD_1RD0LG_0RE---_1LB1RA_1RC0RG_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_14188_13 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD0LA_0RE1LG_1LF0RA_1LC1RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat C A C [1] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14188_14 : ~halts (TM_from_str "1RB0LF_0RC1RE_0RD0LA_1LE0RC_1LF1LG_1LB0LE_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC1LE_0LD0RA_1RE0LC_1RF1RG_1RB0RE_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.
