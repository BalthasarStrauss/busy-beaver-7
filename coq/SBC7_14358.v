(* SBC7_14358.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14358) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14358_00 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0LF_0LE1RD_1LB1LC_0RA0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0RF_0RE1LD_1RB1RC_0LA0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_14358_01 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE1RC_0LG1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE1LC_0RG1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=001111 d1=101111 d1a=1 *)
Lemma sbc7_14358_02 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RA_1LE1RE_1RB1LF_1LB---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LA_1RE1LE_1LB1RF_1RB---_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E G [0] [1] [1;0] [1] [0;0;1;1;1;1] [1;0;1;1;1;1] [1;0;1;0;1;0] [1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14358_03 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE0LB_0RF1LC_0LA1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE0RB_0LF1RC_0RA1LB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14358_04 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE0LB_1RB1LC_0LA1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE0RB_1LB1RC_0RA1LB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14358_05 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE0LB_1RB1LC_0LE1RB_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE0RB_1LB1RC_0RE1LB_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14358_06 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE0LB_1RB1LC_0LE1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE0RB_1LB1RC_0RE1LB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14358_07 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE0LB_1RB1LC_0LE1RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE0RB_1LB1RC_0RE1LB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14358_08 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE0LD_1LB1LC_0LA1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE0RD_1RB1RC_0RA1LB_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14358_09 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE1LB_0RF1LC_0LA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE1RB_0LF1RC_0RA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14358_10 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE1LB_1RB1LC_0LA1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE1RB_1LB1RC_0RA1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14358_11 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE1LB_1RB1LC_0LE1RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE1RB_1LB1RC_0RE1LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14358_12 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD0RF_0LE1LB_1RB1LC_0LE1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1RD0LF_0RE1RB_1LB1RC_0RE1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat F C B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14358_13 : ~halts (TM_from_str "1RB0LG_0RC1LA_1LD1RG_0LE---_0RF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=01110 d1a=011 *)
Lemma sbc7_14358_14 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD0RE_1LE---_0RF1LF_0LA0LA_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1LD0LE_1RE---_0LF1RF_0RA0RA_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G A [0] [0] [0] [0] [1;0;0;1;0] [0;1;1;1;0] [0;0;1;1;1] [0;1;1] [1;0;0;1;0] 15000%N. Qed.
