(* SBC7_20021.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20021) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20021_00 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LF0LD_1RE1LC_0LE0LB_1RA---_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20021_01 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LF0LD_1RE1LC_0LF---_1RA0LB_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_20021_02 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RA0LD_1LE1LF_0RF---_1LG0LB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_20021_03 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RA0LD_1LE1LF_0RF---_1RA0LB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_20021_04 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RA0LD_1LE1LF_0RF---_1RA0LB_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_20021_05 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RA0LD_1RE1LF_0LF---_1LG0LB_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_20021_06 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RA0LD_1RE1LF_0LF---_1RA0LB_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=010101 d1a=01 *)
Lemma sbc7_20021_07 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RF1RD_0LB1LE_---1LD_0LG0RA_0LF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B B A [0] [1] [1;1;0] [1] [1;1;0;1;0;1] [0;1;0;1;0;1] [1;1;0;1;1;0] [0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20021_08 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RA1LD_1LE1LF_0LB0RA_0LB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LA1RD_1RE1RF_0RB0LA_0RB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20021_09 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RA1LD_1LE1LF_0LC0RA_0LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LA1RD_1RE1RF_0RC0LA_0RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20021_10 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RA1LD_1RE1LF_0LB0RA_0LB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LA1RD_1LE1RF_0RB0LA_0RB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20021_11 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RB1LD_1LB1LF_0RE0RA_0LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LB1RD_1RB1RF_0LE0LA_0RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20021_12 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RC1LD_1RE1LF_0LB0RA_0LB0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LC1RD_1LE1RF_0RB0LA_0RB0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20021_13 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RE1LD_1LB1LF_0RE0RA_0LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LE1RD_1RB1RF_0LE0LA_0RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20021_14 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RE1LD_1LE1LF_1LC0RA_0LD0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1RE_0LE1RD_1RE1RF_1RC0LA_0RD0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
