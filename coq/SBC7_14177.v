(* SBC7_14177.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14177) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14177_00 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD0LA_1LD1LE_1LA---_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD0RA_1RD1RE_1RA---_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14177_01 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD0LA_1LE---_1LA1LE_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD0RA_1RE---_1RA1RE_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14177_02 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD0LF_1LD1LE_1LA---_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD0RF_1RD1RE_1RA---_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14177_03 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD0LF_1LD1LE_1LC---_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD0RF_1RD1RE_1RC---_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14177_04 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD0LF_1LE---_1LA1LE_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD0RF_1RE---_1RA1RE_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14177_05 : ~halts (TM_from_str "1RB0LF_0RC0RF_1RD1LE_0RE0LA_1LF1LG_0LC0LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LF_1LD1RE_0LE0RA_1RF1RG_0RC0RB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14177_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LB_1LE0LF_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_14177_07 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LD_1LE1LF_1RF1LC_0RA0RF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F G [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14177_08 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LF_1RE0LE_0RF0LE_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14177_09 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LF_1RE0LE_0RF1RC_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14177_10 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0LG_1RE0LF_1LD0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14177_11 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RE_1RE0LE_0RF0LE_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14177_12 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RE_1RE0LE_0RF0LE_1LC1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14177_13 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RE_1RE0LE_0RF1RC_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_14177_14 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD0RE_1RE0LE_0RF1RC_1LC1RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.
