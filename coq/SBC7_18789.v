(* SBC7_18789.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18789) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_18789_00 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LA1RD_---1RE_1LF0RA_0RD0LA_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18789_01 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LE0LD_0LB0RF_1RF1RC_1LC1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18789_02 : ~halts (TM_from_str "1RB0LG_1LC0RG_1LF1LD_1RC0LE_1RC---_1RB1LA_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_1RF1RD_1LC0RE_1LC---_1LB1RA_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A D [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18789_03 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE0LD_0LB1RB_---1RF_1RA0RC_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18789_04 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RF0LD_0RE0RB_0LB---_0LB0RA_0RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18789_05 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LA1LD_1RE0LE_0LA0RF_0RC0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RA1RD_1LE0RE_0RA0LF_0LC0LD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18789_06 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RE1LD_1RE0LF_1LB0RF_0LA0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1LE1RD_1LE0RF_1RB0LF_0RA0LC_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_18789_07 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RF1LD_1LE0RG_0LC0LF_0RD---_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1LF1RD_1RE0LG_0RC0RF_0LD---_1LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18789_08 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LD0RC_1RE1LA_1RC1LF_---0LD_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RC_1RD0LC_1LE1RA_1LC1RF_---0RD_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18789_09 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LE0LD_0LC1LA_1RF1LB_0RB1LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LA_0RE0RD_0RC1RA_1LF1RB_0LB1RC_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18789_10 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LF1RD_0LA0RE_1LC0RA_---1LA_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RF1LD_0RA0LE_1RC0LA_---1RA_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18789_11 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RF0LD_1LE1LC_1RE1RA_1RB0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18789_12 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RF0LD_1LE1RD_1RE1RA_1RB0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18789_13 : ~halts (TM_from_str "1RB0LG_1LC1RC_1RE0RD_---1RE_1RF0RC_1LF0LA_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18789_14 : ~halts (TM_from_str "1RB0LG_1LC1RC_1RE1RD_---0LE_1RF0RC_1LF0LA_1LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
