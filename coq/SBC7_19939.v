(* SBC7_19939.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19939) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19939_00 : ~halts (TM_from_str "1RB1LG_0LC0RF_0RD0LB_0LE---_1LA1RB_0RG1RA_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_0LD0RB_0RE---_1RA1LB_0LG1LA_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A E [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19939_01 : ~halts (TM_from_str "1RB1LG_0LC0RF_0RD0LD_0LE---_1LA1RB_0RG0RB_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_0LD0RD_0RE---_1RA1LB_0LG0LB_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G D [0] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19939_02 : ~halts (TM_from_str "1RB1LG_0LC0RF_0RF0LD_1LE0RC_1LA0LA_1RD1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_19939_03 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_0LE---_1LA1RB_0RG0RB_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA0RD_0RE---_1RA1LB_0LG0LB_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G D [0] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19939_04 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_0LE---_1LA1RB_0RG1LF_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA0RD_0RE---_1RA1LB_0LG1RF_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F A C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19939_05 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_1LE0RA_1LB0RD_1RC1LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA0RD_1RE0LA_1RB0LD_1LC1RF_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [1] [0;0] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19939_06 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LA0LD_1LE0RC_1RF0LB_1LC1RF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_1RA0RD_1RE0LC_1LF0RB_1RC1LF_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19939_07 : ~halts (TM_from_str "1RB1LG_0LC0RF_1LD0RB_0RE0RC_---1RF_1RG1RD_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19939_08 : ~halts (TM_from_str "1RB1LG_0LC0RF_1RF0LD_1LE1LB_1LA1LB_1RE1RC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC0LF_1LF0RD_1RE1RB_1RA1RB_1LE1LC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19939_09 : ~halts (TM_from_str "1RB1LG_0LC0RG_1RF0LD_0RE0LD_1LB1RC_0RE1LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19939_10 : ~halts (TM_from_str "1RB1LG_0LC0RG_1RF0LD_0RE0LF_1LB1RC_0RE1LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19939_11 : ~halts (TM_from_str "1RB1LG_0LC1LB_1RF1RD_1RE0RG_0LE0LB_0RA---_1RC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_19939_12 : ~halts (TM_from_str "1RB1LG_0LC1LD_1LA0LB_1LA1RE_---0RF_0RG1RA_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1RA0RB_1RA1LE_---0LF_0LG1LA_1RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;1;1;1;0] [1;0;1;1;1;0] [0;1;0;0;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19939_13 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RE1LA_0RF0LE_0RF0LB_1LB0RB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RD_1LE1RA_0LF0RE_0LF0RB_1RB0LB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19939_14 : ~halts (TM_from_str "1RB1LG_0LC1LE_---0RD_0LE0LG_1LA0RF_1RE1LF_1LD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC1RE_---0LD_0RE0RG_1RA0LF_1LE1RF_1RD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
