(* SBC7_19507.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19507) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19507_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0LE0LC_1LF0RA_1RB1LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0RE0RC_1RF0LA_1LB1RA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19507_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0LE0LC_1LF0RA_1RB1LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0RE0RC_1RF0LA_1LB1RF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19507_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0LE0LC_1LF0RF_1RB1LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0RE0RC_1RF0LF_1LB1RA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19507_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0LE0LC_1LF0RF_1RB1LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0RE0RC_1RF0LF_1LB1RF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19507_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0RE0LC_0LB1LE_1RB1LA_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0LE0RC_0RB1RE_1LB1RA_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19507_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LG_0RE0LC_0LB1LE_1RB1LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RG_0LE0RC_0RB1RE_1LB1RF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_19507_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RD_0LE0LE_0LB1LF_1RA0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [0] [1] [0] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;0;1;1] (@nil Sym) [0;0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19507_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0RF_1LE1RD_1LB1LG_---1RC_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0LF_1RE1LD_1RB1RG_---1LC_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19507_08 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LB_1LE0RE_1RB0LC_---0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RB_1RE0LE_1LB0RC_---0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19507_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LB_1LE0RE_1RB0LC_---0RG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RB_1RE0LE_1LB0RC_---0LG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19507_10 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LB_1LE0RE_1RB0LC_---0RG_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RB_1RE0LE_1LB0RC_---0LG_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19507_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LA0RA_1RB1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RA0LA_1LB1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19507_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LA0RA_1RB1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RA0LA_1LB1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19507_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LA0RF_1RB1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RA0LF_1LB1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19507_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0LE0LC_1LA0RF_1RB1LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0RE0RC_1RA0LF_1LB1RF_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
