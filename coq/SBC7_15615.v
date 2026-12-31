(* SBC7_15615.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15615) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_15615_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0RF_1LE1LD_1LB1LG_0RD1RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD0LF_1RE1RD_1RB1RG_0LD1LB_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C D [1] [1] [0;1;0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15615_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_---1LC_0LB0LG_1RB1LA_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_---1RC_0RB0RG_1LB1RA_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15615_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_---1LC_0LB0LG_1RB1LA_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_---1RC_0RB0RG_1LB1RA_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15615_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_---1LC_0LB0LG_1RB1LA_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_---1RC_0RB0RG_1LB1RA_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15615_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_---1LC_0LB0LG_1RB1LF_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_---1RC_0RB0RG_1LB1RF_0LE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15615_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_---1LC_0LB0LG_1RB1LF_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_---1RC_0RB0RG_1LB1RF_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15615_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_---1LC_0LB0LG_1RB1LF_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_---1RC_0RB0RG_1LB1RF_1RC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01010 d1=11010 d1a=1 *)
Lemma sbc7_15615_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_0LA0LC_1LB0LG_1RB0RF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_0RA0RC_1RB0RG_1LB0LF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [1] [0;1;0] [1] [0;1;0;1;0] [1;1;0;1;0] [0;1;0;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_15615_08 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD---_0LE0RA_1RE1LF_0LD1LB_1LD1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0RD---_0RE0LA_1LE1RF_0RD1RB_1RD1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_15615_09 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD1RD_1LE0RA_1LF0LC_1LB1LB_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_0RD1LD_1RE0LA_1RF0RC_1RB1RB_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15615_10 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD0LE_1LA0RE_0RG1RF_0LC---_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15615_11 : ~halts (TM_from_str "1RB1LC_1LA0RG_0RD1RB_0LA1RE_0RF0LE_1LB0RC_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15615_12 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0LE_0RE1RE_---1LF_0LB0LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD0RE_0LE1LE_---1RF_0RB0RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15615_13 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0LE_0RE1RE_---1LF_0LB0LC_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD0RE_0LE1LE_---1RF_0RB0RC_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G C F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15615_14 : ~halts (TM_from_str "1RB1LC_1LA0RG_1LD0LE_1RC1LF_---1RD_1LB0LD_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LG_1RD0RE_1LC1RF_---1LD_1RB0RD_0LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
