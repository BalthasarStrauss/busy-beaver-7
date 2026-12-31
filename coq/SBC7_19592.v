(* SBC7_19592.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19592) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19592_00 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RD0LB_0LA1RE_0RF0RG_---1LG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19592_01 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RD0LB_0LA1RE_1RF0RG_---0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19592_02 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RD0LB_0LA1RE_1RF0RG_---1LD_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19592_03 : ~halts (TM_from_str "1RB1LD_1LC0RE_0RF0RA_1LA0RG_0LD0RC_1LF0LE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_0LF0LA_1RA0LG_0RD0LC_1RF0RE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F E [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19592_04 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_0LE0LA_0RF1LG_0LC1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_0RE0RA_0LF1RG_0RC1LB_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19592_05 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA0RD_0LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA0LD_0RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19592_06 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA0RD_0LG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA0LD_0RG0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19592_07 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA0RD_1LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA0LD_1RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19592_08 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA0RD_1LG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA0LD_1RG0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19592_09 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA0RG_0LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA0LG_0RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19592_10 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA0RG_1LB0LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA0LG_1RB0RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19592_11 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA0RG_1LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA0LG_1RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19592_12 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA1RA_0LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA1LA_0RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19592_13 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA1RA_1LB0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA1LA_1RB0RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19592_14 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LC_0LE0LF_1RA1RA_1LG0LD_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RC_0RE0RF_1LA1LA_1RG0RD_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
