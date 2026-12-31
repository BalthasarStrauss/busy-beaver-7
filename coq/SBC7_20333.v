(* SBC7_20333.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20333) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20333_00 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RA_0LE1LD_0RC1LD_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20333_01 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RE_1LB1LD_---1RF_1RG0RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20333_02 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RF_0LE1LD_1RB1LD_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20333_03 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RF_1RB1LE_0LD1LE_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20333_04 : ~halts (TM_from_str "1RB1RF_1RC0LD_1RD0RG_1LE0RB_0RF0LE_0LD1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20333_05 : ~halts (TM_from_str "1RB1RF_1RC0LE_0LD1RA_---0LE_1LB1LE_1RG0RG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20333_06 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1LC_1LA1LF_---1LB_1RA0LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20333_07 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1LG_1LE1RC_0LA0RG_0LC---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD1RG_1RE1LC_0RA0LG_0RC---_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20333_08 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1LG_1LE1RC_0LA1RC_0LC---_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD1RG_1RE1LC_0RA1LC_0RC---_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20333_09 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD1RA_1RE---_1LB1LE_1RG0RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_20333_10 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1RF_1LE0LE_0RC1LB_1RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_20333_11 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1RF_1LE1RE_0RC1LB_1RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20333_12 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD---_0LB1RF_0RA1LD_1RG1LB_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20333_13 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1LC_0LB1RG_0RF1LB_1RA0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20333_14 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1LC_0LB1RG_0RF1LB_1RA0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
