(* SBC7_19508.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19508) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19508_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LA0RF_1RE1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RA0LF_1LE1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19508_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LA0RF_1RE1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RA0LF_1LE1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19508_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LF0RA_1RB1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RF0LA_1LB1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19508_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LF0RA_1RB1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RF0LA_1LB1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19508_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LF0RF_1RB1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RF0LF_1LB1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19508_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LF0RF_1RB1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RF0LF_1LB1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19508_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0RE0LC_0LB1LE_1RB1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0LE0RC_0RB1RE_1LB1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19508_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0RE0LC_0LB1LE_1RB1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0LE0RC_0RB1RE_1LB1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_19508_08 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RD_1RA0LE_---0LB_1RA0RG_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=10001 d1=10101 d1a=101 *)
Lemma sbc7_19508_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RD_1RA0LE_---0LB_1RA0RG_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1] [1] [1;0;0;0;1] [1;0;1;0;1] [1;1;1;0;0] [1;0;1] [1;1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19508_10 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RE_0LE0RB_1RF0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19508_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1RE_1RE1LG_1LA0LE_1RA0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19508_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RC1LD_---1LE_0LB0LG_1RB1LA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LC1RD_---1RE_0RB0RG_1LB1RA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19508_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RC1LD_---1LE_0LB0LG_1RB1LF_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LC1RD_---1RE_0RB0RG_1LB1RF_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19508_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD1LE_---1LC_0LB0LG_1RB1LA_1LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD1RE_---1RC_0RB0RG_1LB1RA_1RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
