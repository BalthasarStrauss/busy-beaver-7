(* SBC7_15186.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15186) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LB0LD_1LE1LA_1RB0LA_0RB1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RB0RD_1RE1RA_1LB0RA_0LB1RE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LC0LD_1LE1LA_0RD0LA_0RB0LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RC0RD_1RE1RA_0LD0RA_0LB0RE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_02 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LC0LD_1LE1LA_0RD0LA_0RB0LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RC0RD_1RE1RA_0LD0RA_0LB0RE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_03 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LC0LD_1LE1LA_0RD0LA_0RB1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RC0RD_1RE1RA_0LD0RA_0LB1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LC0LD_1LE1LA_0RD0LA_0RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RC0RD_1RE1RA_0LD0RA_0LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LC0LD_1LE1LA_0RD0LA_0RB1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RC0RD_1RE1RA_0LD0RA_0LB1RE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LC0LD_1LE1LA_0RD0LA_0RB1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RC0RD_1RE1RA_0LD0RA_0LB1RE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LC0LD_1LE1LA_0RF0LA_0RB1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RC0RD_1RE1RA_0LF0RA_0LB1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LC0LD_1LE1LA_0RF0LA_0RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RC0RD_1RE1RA_0LF0RA_0LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LC0LD_1LE1LA_1RB0LA_0RB1LA_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RC0RD_1RE1RA_1LB0RA_0LB1RA_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_10 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LC0LD_1LE1LA_1RB0LA_0RB1LA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RC0RD_1RE1RA_1LB0RA_0LB1RA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_11 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LC0LD_1LE1LA_1RB0LA_0RB1LE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RC0RD_1RE1RA_1LB0RA_0LB1RE_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15186_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LC0LD_1LE1LA_1RB0LA_0RB1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1RC0LF_1RC0RD_1RE1RA_1LB0RA_0LB1RE_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_15186_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LB_0LE0LF_1RF---_0RA0LB_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15186_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LC_1RD0RE_1RB0LA_1RE0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
