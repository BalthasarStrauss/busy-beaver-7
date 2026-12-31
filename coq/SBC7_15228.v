(* SBC7_15228.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15228) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_15228_00 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD1LF_1LF0LE_1LF1LE_1RB0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_0RD1RF_1RF0RE_1RF1RE_1LB0RB_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15228_01 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD1RE_0LF0RE_1LC0RB_1RA0LD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_15228_02 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD1RE_1RA0LC_1LD1RF_0RD0RB_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15228_03 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LD_0LD1LE_---1LF_0LG1RD_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15228_04 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LD_0LD1LE_0LF1LE_1RF1RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15228_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LD_1RE1LD_0LC1RF_1RB1LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15228_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LE_0LD1LE_---1LF_0LG1RD_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15228_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LE_0LD1LE_0LF1LE_1RF1RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15228_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LE_1LB---_0LF1LE_1RF1RB_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15228_09 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LE_1LB---_0LF1LE_1RF1RB_0LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15228_10 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LE_1LB---_0LF1LE_1RF1RB_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15228_11 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LE_1LB---_0LF1LE_1RF1RB_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15228_12 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LE_1LE---_0LF1LE_1RF1RB_0LB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15228_13 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LE_1LE---_0LF1LE_1RF1RB_1LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15228_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LE_1LE---_0LF1LE_1RF1RB_1LD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
