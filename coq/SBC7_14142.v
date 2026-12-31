(* SBC7_14142.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14142) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14142_00 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RD0RB_1LE0RC_1RG1LA_0RE1LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14142_01 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RD0RB_1LE1LB_1RG1LA_0RE1LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14142_02 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RB_0RD0LA_0LG---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_0RG---_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14142_03 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RB_0RD0LA_0LG---_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_0RG---_1LE1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14142_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RB_0RD0LA_0LG---_1RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_0RG---_1LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14142_05 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RB_0RD0LA_0RG---_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_0LG---_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14142_06 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RB_0RD0LA_1RG---_0LG0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_0LD0RA_1LG---_0RG0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14142_07 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RB_0RD1LA_0RA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_0LD1RA_0LA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14142_08 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RB_0RD1LA_0RF0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_0LD1RA_0LF0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14142_09 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RB_0RD1LA_1RA0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_0LD1RA_1LA0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14142_10 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RB_0RD1LF_0LG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_0LD1RF_0RG0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14142_11 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RB_0RD1RF_0LC1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LB_0LD1LF_0RC1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14142_12 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LB0RF_0RD0LA_0LC1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RB0LF_0LD0RA_0RC1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_14142_13 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RE1LD_1LE1LF_1LC1RA_---0RG_0RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LE_1LE1RD_1RE1RF_1RC1LA_---0LG_0LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=101111 d1a=1 *)
Lemma sbc7_14142_14 : ~halts (TM_from_str "1RB0LF_0LC1RE_1RF0LD_1LA---_1LB0RC_0RG1LE_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G F [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [1;0;0;1;0;0] [1] [1;0;1;0] 15000%N. Qed.
