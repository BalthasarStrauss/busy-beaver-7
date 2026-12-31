(* SBC7_13626.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13626) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13626_00 : ~halts (TM_from_str "1RB0LD_0LC1LD_1RB1RD_0RE0RG_1LF1RC_0LA---_0LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13626_01 : ~halts (TM_from_str "1RB0LD_0LC1LD_1RD1LA_0RF0LE_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RD_1LD1RA_0LF0RE_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13626_02 : ~halts (TM_from_str "1RB0LD_0LC1LD_1RD1LB_0RE---_1LB1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13626_03 : ~halts (TM_from_str "1RB0LD_0LC1LD_1RD1LB_0RE---_1LG1RF_0RG0LA_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B F D [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13626_04 : ~halts (TM_from_str "1RB0LD_0LC1LD_1RE1LA_0RF0LE_0RF0LG_1LB0RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RD_1LE1RA_0LF0RE_0LF0RG_1RB0LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13626_05 : ~halts (TM_from_str "1RB0LD_0LC1LD_1RF1RD_1LE1RC_0LB0RA_0RG---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_13626_06 : ~halts (TM_from_str "1RB0LD_0LC1LE_0RD1RC_1LA0RA_0LB0LF_1RB0LG_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RE_0LD1LC_1RA0LA_0RB0RF_1LB0RG_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G E [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13626_07 : ~halts (TM_from_str "1RB0LD_0LC1LE_0RE1LD_0LE1LG_1RF0LB_1LB0RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RE_0LE1RD_0RE1RG_1LF0RB_1RB0LF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13626_08 : ~halts (TM_from_str "1RB0LD_0LC1LF_---1RD_0RE1RF_1LF1RA_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13626_09 : ~halts (TM_from_str "1RB0LD_0LC1LF_0LA1RD_0RE1RF_1LC1RA_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13626_10 : ~halts (TM_from_str "1RB0LD_0LC1LF_0RB1RD_0RE1RF_1LC1RA_0LA0RG_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_13626_11 : ~halts (TM_from_str "1RB0LD_0LC1LF_0RD1RC_1LE0RA_1RB0LG_0LB0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RF_0LD1LC_1RE0LA_1LB0RG_0RB0RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G F [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13626_12 : ~halts (TM_from_str "1RB0LD_0LC1LF_1LA1RC_1RE0RB_1LD1RG_1LD---_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13626_13 : ~halts (TM_from_str "1RB0LD_0LC1LF_1LD0RC_0LE---_1RA1LF_0LA0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RF_1RD0LC_0RE---_1LA1RF_0RA0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13626_14 : ~halts (TM_from_str "1RB0LD_0LC1LF_1LD0RC_0LE---_1RA1LG_0LE0RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1RF_1RD0LC_0RE---_1LA1RG_0RE0LF_0RA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
