(* SBC7_16332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_16332_00 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RF_1RA0LA_0LB0RG_1RA1RE_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=1 *)
Lemma sbc7_16332_01 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0RF_1RA0LA_0LB0RG_1RE1RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16332_02 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD---_0LA0RF_0LD0RD_1LE0RG_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16332_03 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD---_1LB1RE_0RG0LF_0LA1RF_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16332_04 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LF_1RE1LD_0LF1RG_1LC0RE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16332_05 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RG_1LB1RE_0RC0LF_0LA1LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16332_06 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RG_1LB1RE_0RC0LF_0LA1LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16332_07 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RG_1LB1RE_0RC0LF_0LA1LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16332_08 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RG_1LB1RE_0RC0LF_0LA1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16332_09 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RG_1LB1RE_0RC0LF_0LA1RF_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16332_10 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RG_1LE1RE_0RC0LF_0LA1LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16332_11 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RG_1LE1RE_0RC0LF_0LA1LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_16332_12 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RA_1LA0LA_1RE0LF_0RF0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_16332_13 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RB_---1LA_1LF1LG_1RC0LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LB_---1RA_1RF1RG_1LC0RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16332_14 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1LE_---0LA_0LF0RB_1LA0LG_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1RE_---0RA_0RF0LB_1RA0RG_0RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
