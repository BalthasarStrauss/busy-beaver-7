(* SBC7_15323.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15323) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15323_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_1LA0LA_1RG1RF_0RC0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15323_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LA---_0RC0LG_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15323_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LA---_0RC0RG_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15323_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LA0RC_0RC0RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15323_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LA1RD_0RB0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15323_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LA1RG_1LE0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15323_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_0RE0LA_1LE1RD_0RB0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15323_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_1LD0LG_0RC0RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15323_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_1LD1RG_1LE0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15323_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_0RE0LA_1LF---_1RB0RC_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15323_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RG_1RE0LA_1LF0RC_---1RB_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15323_11 : ~halts (TM_from_str "1RB1LA_1RC1LE_0RD0LA_1LB0RB_---1RF_1LG1RG_0LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15323_12 : ~halts (TM_from_str "1RB1LA_1RC1LE_1LD0LG_1LF1LB_0LC1RE_0RG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1RE_1RD0RG_1RF1RB_0RC1LE_0LG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_15323_13 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD---_0LB1RG_1RG0LF_1LE0LA_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15323_14 : ~halts (TM_from_str "1RB1LA_1RC1LE_1RD0RG_0LA---_0LA1RF_0LA0RB_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
