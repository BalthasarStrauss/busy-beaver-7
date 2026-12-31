(* SBC7_19984.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19984) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19984_00 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RE_0LB0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LE_0RB0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19984_01 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RE_0LB0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LE_0RB0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19984_02 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RE_1RD0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LE_1LD0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19984_03 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RF_0LE0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LF_0RE0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19984_04 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RF_0LE0LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LF_0RE0RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19984_05 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RF_1RB0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LF_1LB0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19984_06 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RG_0LE0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LG_0RE0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_19984_07 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_0RA0RG_0RA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_0LA0LG_0LA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D C [0] [0] [1;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [1;1;0;1;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19984_08 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_1LB0RA_0LB0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_1RB0LA_0RB0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19984_09 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_1LB0RA_1LB0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_1RB0LA_1RB0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_19984_10 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1LA1LF_1LB0RA_1RD0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1RA1RF_1RB0LA_1LD0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19984_11 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD0LC_1RE1LA_0LE1RF_0RA---_1RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD0RC_1LE1RA_0RE1LF_0LA---_1LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19984_12 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RA0LD_1LA0RF_1RD---_1RD1RC_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19984_13 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RC0LD_1RE1LF_0RF0LC_0LA0RB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1LE_0LC0RD_1LE1RF_0LF0RC_0RA0LB_1LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_19984_14 : ~halts (TM_from_str "1RB1LG_1LC1RE_0RF0LD_0LE1LB_1RC0LA_1RB0RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.
