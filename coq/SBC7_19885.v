(* SBC7_19885.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19885) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19885_00 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LG_1LA1RE_0LG0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RG_1RA1LE_0RG0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19885_01 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LG_1LA1RE_1LC0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RG_1RA1LE_1RC0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19885_02 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LG_1LA1RE_1RA0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RG_1RA1LE_1LA0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19885_03 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0LD_0LC1LG_1LA1RE_1RE0LA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_0LE0RD_0RC1RG_1RA1LE_1LE0RA_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19885_04 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE0RD_---1RE_1LA1RG_1RA0LE_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19885_05 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RE1RD_---1RE_1LA1RG_1RA0LE_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19885_06 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RG0LD_1LE0LB_1RA0LD_---1RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19885_07 : ~halts (TM_from_str "1RB1LF_1LC0RC_0RG0LD_1LE0LD_1RA0LD_---1RG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19885_08 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0LD_1LE1LG_1RF0LD_0RF0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19885_09 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0LD_1LE1LG_1RF0LD_0RF0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19885_10 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0LD_1LE1LG_1RF0LD_1RB0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19885_11 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RA0LD_1LE1LG_1RF0LD_1RB0RF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_19885_12 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RD1LD_0LE0LE_1LA0RA_0LG---_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1LD1RD_0RE0RE_1RA0LA_0RG---_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [1] [0;0;1] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_19885_13 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RF1LD_0LE---_1LA1RF_0LG0LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LC_1LF1RD_0RE---_1RA1LF_0RG0RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E G [1] [0] [0;1;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_19885_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA0LD_1RE1LB_1RA0LB_0LG1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA0RD_1LE1RB_1LA0RB_0RG1LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C G [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.
