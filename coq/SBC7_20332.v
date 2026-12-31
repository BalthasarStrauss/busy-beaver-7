(* SBC7_20332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20332_00 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LE_1LE1RF_0LB0RG_0RE0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20332_01 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LB1LD_1LE---_1RA0RC_1RG0RA_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20332_02 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD0RA_1RG1RE_1LG1LF_0RB0LE_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20332_03 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD0RG_0RA0LE_1LB1LF_0RB---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20332_04 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB---_0LE1LD_1RE1RF_1RB0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20332_05 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB---_0LE1LD_1RE1RF_1RB0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20332_06 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB---_1RE1LD_1RA1LB_0RA0LG_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20332_07 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB1RE_1LB1LD_---1RF_1RG0RG_0LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20332_08 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB1RE_1LB1LD_---1RF_1RG0RG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20332_09 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LB1RE_1LB1LD_---1RF_1RG0RG_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20332_10 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD---_0LF0LE_0RA1RD_1RG1LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20332_11 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD---_1RE1LD_1RA1LB_0RA0RG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20332_12 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB---_0LE1LD_1RE1RF_1RB0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20332_13 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB---_0LE1LD_1RE1RF_1RB0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_20332_14 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1LF_1LG1RE_0RA0RA_1LC0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1RF_1RG1LE_0LA0LA_1RC0RE_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F D [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [0;1;1;1] 15000%N. Qed.
