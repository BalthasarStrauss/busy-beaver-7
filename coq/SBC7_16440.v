(* SBC7_16440.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16440) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16440_00 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RE0LD_0RB---_1LB0RC_0LE0LG_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1LE0RD_0LB---_1RB0LC_0RE0RG_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16440_01 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RE0LD_0RB---_1LB0RC_0LE0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1LE0RD_0LB---_1RB0LC_0RE0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16440_02 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RE0LD_0RB---_1LB0RC_0LE0LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1LE0RD_0LB---_1RB0LC_0RE0RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16440_03 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RE1LD_1RE---_1LB0RC_0LE0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1LE1RD_1LE---_1RB0LC_0RE0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16440_04 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RE1LD_1RE---_1LB0RC_0LE0LG_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1LE1RD_1LE---_1RB0LC_0RE0RG_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16440_05 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RE1LD_1RE---_1LB0RC_0LE0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1LE1RD_1LE---_1RB0LC_0RE0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16440_06 : ~halts (TM_from_str "1RB1LF_1LC1LA_1RE1LD_1RE---_1LB0RC_0LE0LG_1LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1LE1RD_1LE---_1RB0LC_0RE0RG_1RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_16440_07 : ~halts (TM_from_str "1RB1LF_1LC1LB_0LA0LD_1LE---_0RF0RF_1LA0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RB_0RA0RD_1RE---_0LF0LF_1RA0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F B [1] [1] [0;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_16440_08 : ~halts (TM_from_str "1RB1LF_1LC1LB_1LD0RB_0LE0LB_1LF1RG_0RE---_1LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RB_1RD0LB_0RE0RB_1RF1LG_0LE---_1RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16440_09 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LA0LG_1RD0RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RA0RG_1LD0LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16440_10 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LF0LG_1RD1RE_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RF0RG_1LD1LE_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16440_11 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1LE0RA_1LF0LG_1RF0RA_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1RE0LA_1RF0RG_1LF0LA_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16440_12 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1RE0RA_0LA0LA_1RD1LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1LE0LA_0RA0RA_1LD1RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F E [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_16440_13 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0LD_1RE0RA_0LA0RG_1RD1LG_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0RD_1LE0LA_0RA0LG_1LD1RG_0RE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A F E [0] [1] [1;1] [1] [0;0;1;1] [0;1;1;1] [1;1;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16440_14 : ~halts (TM_from_str "1RB1LF_1LC1LD_---0RD_0LF1RE_1LA1RB_1LG0LC_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RD_---0LD_0RF1LE_1RA1LB_1RG0RC_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
