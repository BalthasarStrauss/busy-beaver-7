(* SBC7_17297.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17297) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17297_00 : ~halts (TM_from_str "1RB1RG_1LC0LG_0RG0RD_0RE1RD_1LF1LB_0LA---_1LE0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RG_0LG0LD_0LE1LD_1RF1RB_0RA---_1RE0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1101 d1a=- *)
Lemma sbc7_17297_01 : ~halts (TM_from_str "1RB1RG_1LC0LG_1RF1LD_0LE1RB_1LC1LE_---0RA_1RG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0RG_1LF1RD_0RE1LB_1RC1RE_---0LA_1LG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=1 *)
Lemma sbc7_17297_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE1LF_0RD1RC_1LA0LB_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_1RE1RF_0LD1LC_1RA0RB_1LD1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17297_03 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RB_1RE1LF_---1RD_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17297_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RB_1RE1LF_---1RD_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17297_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RB_1RE1LF_---1RD_1LC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17297_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RB_1RE1LF_---1RG_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17297_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RB_1RE1LF_---1RG_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17297_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RB_1RF---_1RE0RB_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17297_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RB_1RF---_1RE1LA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17297_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RB_1RF---_1RE1LA_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17297_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RB_1RF---_1RF0RB_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17297_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RB_1RF---_1RF1LA_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17297_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RB_1RF---_1RF1LA_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17297_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LD0LB_0LE0RG_1RF---_1RE0RB_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
