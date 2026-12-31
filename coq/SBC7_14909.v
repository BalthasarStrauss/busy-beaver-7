(* SBC7_14909.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14909) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14909_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC1RB_0LA1RF_1RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14909_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC1RB_0LA1RF_1RG1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14909_02 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC1RB_0LA1RF_1RG1LD_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14909_03 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC1RB_0LA1RF_1RG1LD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14909_04 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC1RD_0LA1RF_1RG0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14909_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC1RE_0LA0RF_0RG1LA_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14909_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC1RE_0LA0RF_0RG1LA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14909_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC1RE_0LA1RF_0RG0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14909_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RE0LD_1LC1RE_0LA1RF_1RG0RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14909_09 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF0LD_1LA---_0RB0LC_1LG0LF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF0RD_1RA---_0LB0RC_1RG0RF_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14909_10 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF0LD_1LA---_0RB0LC_1LG0LF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF0RD_1RA---_0LB0RC_1RG0RF_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14909_11 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF0LD_1LA---_0RB1LB_1LG0LF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF0RD_1RA---_0LB1RB_1RG0RF_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_14909_12 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF0LD_1LA---_0RB1LB_1LG0LF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF0RD_1RA---_0LB1RB_1RG0RF_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14909_13 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF0LD_1LA---_0RB1LB_1LG0LF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF0RD_1RA---_0LB1RB_1RG0RF_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_14909_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RG0LD_0RE---_0LF1LA_1LG0LF_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0LA_1LG0RD_0LE---_0RF1RA_1RG0RF_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.
