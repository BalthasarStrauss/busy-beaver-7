(* SBC7_14365.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14365) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14365_00 : ~halts (TM_from_str "1RB0LG_0RC1RC_0LD1RE_1LB1LF_0RF0LA_1LC0RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_0RD1LE_1RB1RF_0LF0RA_1RC0LC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14365_01 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_0LE1RF_1LD0LA_0RB0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14365_02 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_0LE1RF_1LD0LA_0RB1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14365_03 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_0LE1RF_1LD0LA_0RB1RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14365_04 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_0LE1RF_1LD0LA_0RB1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14365_05 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_0LE1RF_1LD0LA_1LB0LA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14365_06 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_0LE1RF_1LD0LA_1LB0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14365_07 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_0LE1RF_1LD0LA_1LB1RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_14365_08 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RB_0LE1RF_1LD0LA_1LB1RB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14365_09 : ~halts (TM_from_str "1RB0LG_0RC1RC_1LD0LF_0LE0RA_1RB1LC_0RE---_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1LC_1RD0RF_0RE0LA_1LB1RC_0LE---_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14365_10 : ~halts (TM_from_str "1RB0LG_0RC1RC_1RD1RE_0RE0RC_1RF0LD_0LA---_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14365_11 : ~halts (TM_from_str "1RB0LG_0RC1RD_0LD---_1LE1RF_1RD0LB_1RG1RA_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14365_12 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA---_0RE1RF_1LF0RB_0RA0LB_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14365_13 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA---_0RE1RF_1LF0RB_0RA0RE_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14365_14 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LA---_1LD1RE_0RA0RF_0LG0RB_0LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E B [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.
