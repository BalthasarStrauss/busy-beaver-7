(* SBC7_16645.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16645) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16645_00 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LE0LD_0LC1LC_1RE0RB_1RG0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16645_01 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LE0RD_0RB0LB_1RD1RB_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16645_02 : ~halts (TM_from_str "1RB1RB_1LC1RF_0RA0LD_0LE0RG_1RC1LC_1LD0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16645_03 : ~halts (TM_from_str "1RB1RB_1LC1RF_0RA0LD_0LE1RG_1RC0LA_1LD---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A E [0] [0] [0;1;0] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16645_04 : ~halts (TM_from_str "1RB1RB_1LC1RF_0RA0LD_1LE---_1RB0LG_0LG1LE_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_0LA0RD_1RE---_1LB0RG_0RG1RE_0RC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16645_05 : ~halts (TM_from_str "1RB1RB_1LC1RF_0RA0LD_1LE---_1RB0LG_1LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_0LA0RD_1RE---_1LB0RG_1RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16645_06 : ~halts (TM_from_str "1RB1RB_1LC1RF_0RE0LD_1LE---_1RB0LG_1LG1LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LF_0LE0RD_1RE---_1LB0RG_1RG1RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16645_07 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RD0LC_0RE1LA_0LB1RE_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16645_08 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RD0LC_0RE1LA_0LB1RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16645_09 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RE1LD_0LB0LG_1LD0RA_0RE0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16645_10 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RF0LD_0LE---_1LB1LF_1RG0RA_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16645_11 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RF0LD_0LE---_1LB1LF_1RG0RA_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16645_12 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RF0LD_0LE---_1LB1LF_1RG0RA_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16645_13 : ~halts (TM_from_str "1RB1RB_1LC1RG_0LD1RD_0LA1LE_0LG0LF_0RG---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LG_0RD1LD_0RA1RE_0RG0RF_0LG---_0LB0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16645_14 : ~halts (TM_from_str "1RB1RB_1LC1RG_0RA0LD_1LE---_1RF0LF_0LC0RA_1LF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC1LG_0LA0RD_1RE---_1LF0RF_0RC0LA_1RF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
