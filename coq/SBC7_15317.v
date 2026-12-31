(* SBC7_15317.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15317) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15317_00 : ~halts (TM_from_str "1RB1LA_1LC1RG_1RB1LD_1LE1LB_1LF0RF_0RA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LG_1LB1RD_1RE1RB_1RF0LF_0LA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15317_01 : ~halts (TM_from_str "1RB1LA_1RC0LC_0LA0LD_1RA1RE_0RF---_0RB1RG_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15317_02 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0LA_1LF1RE_1LA1RF_0RD0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_15317_03 : ~halts (TM_from_str "1RB1LA_1RC0LC_1LD0RA_1LG0LE_1RD1LF_0RG---_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RC_1RD0LA_1RG0RE_1LD1RF_0LG---_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E D [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15317_04 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD0LA_0RE0RG_1LD1RF_1LA1RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15317_05 : ~halts (TM_from_str "1RB1LA_1RC0LC_1RD0LE_1LC0RF_0LA1RD_1RG0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15317_06 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RE_---0LE_1RF0RG_1RB0LF_1LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15317_07 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LB0RD_0RF1LE_1RF1RA_1RG0RB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15317_08 : ~halts (TM_from_str "1RB1LA_1RC0LD_1LA0RD_0RF1LE_1RF1RA_0RG0RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15317_09 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0RD_0RE1LG_1RF0RB_0LA---_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15317_10 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0RE_1LA1LE_1RC1LF_0LG---_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RD_1LD0LE_1RA1RE_1LC1RF_0RG---_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A G [1] [1] [0;1;0] [1] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15317_11 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0RE_1LE1LF_0RG1LF_1RG1LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15317_12 : ~halts (TM_from_str "1RB1LA_1RC0LD_1RD0RE_1LE1LF_0RG1LF_1RG1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_15317_13 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD---_1RF1LE_0LG0LC_1RC0RD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0RE_1RD---_1LF1RE_0RG0RC_1LC0LD_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C G [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15317_14 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RE_1RF1RA_0RF1LD_1RG0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
