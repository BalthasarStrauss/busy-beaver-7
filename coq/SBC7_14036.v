(* SBC7_14036.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14036) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14036_00 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1RD_0RF1RE_1LA0LD_1RC0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14036_01 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RA1RD_0RF1RE_1LA0LD_1RC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14036_02 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RB1LD_1RA1LA_0RB1RF_0RF1RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14036_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RC1LD_1RA1LA_0RC1RF_0RF1RD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14036_04 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RD0LC_1LA0RF_0RB0LC_0LC1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14036_05 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RE0LD_0RB0LA_0RF0RF_0LA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14036_06 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF0LD_0LE---_0RF1LG_1LA0RD_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LF0RD_0RE---_0LF1RG_1RA0LD_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14036_07 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF0LD_0LE---_0RF1LG_1LA0RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LG_1LF0RD_0RE---_0LF1RG_1RA0LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14036_08 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF1LD_1RA1RB_---0RF_0LB0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14036_09 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF1LD_1RA1RB_---0RF_0LB0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14036_10 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF1LD_1RA1RB_---0RF_0LB0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14036_11 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF1LD_1RA1RB_---1LC_0LB0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14036_12 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF1LD_1RA1RB_---1LC_0LB0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14036_13 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF1LD_1RA1RB_---1LC_1LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14036_14 : ~halts (TM_from_str "1RB0LE_1LC0RG_1RF1LD_1RA1RB_---1LC_1LD0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
