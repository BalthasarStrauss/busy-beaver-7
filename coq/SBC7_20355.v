(* SBC7_20355.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20355) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20355_00 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LD1RC_1RF0RE_1LB1RF_1RA1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_20355_01 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LE0RD_1LB0RF_0RF0RD_1LA0LE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20355_02 : ~halts (TM_from_str "1RB1RG_0LC1RA_0LE0RD_1LB1RB_0RF0RD_1LA0LE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_20355_03 : ~halts (TM_from_str "1RB1RG_0LC1RC_1LF0RD_0RE0RA_1RC0LD_1LA0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=00010 d1=01110 d1a=011 *)
Lemma sbc7_20355_04 : ~halts (TM_from_str "1RB1RG_0LC1RC_1LF0RD_0RE0RA_1RC1RC_1LA0LB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;0;1;0] [0;1;1;1;0] [0;1;1;1;0] [0;1;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20355_05 : ~halts (TM_from_str "1RB1RG_0LC1RD_0LF0LD_0RE0RE_1LB0RA_1RF1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20355_06 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LB0LD_1RE0LA_0RF0RC_0RB0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_20355_07 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LF0LD_0RE0RE_1LB0RA_1RA1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_20355_08 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LF0LD_0RE0RE_1LB0RA_1RA1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20355_09 : ~halts (TM_from_str "1RB1RG_0LC1RE_---1LD_1RE0LF_0RG1LD_1LA0LB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LE_---1RD_1LE0RF_0LG1RD_1RA0RB_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20355_10 : ~halts (TM_from_str "1RB1RG_0LC1RE_---1RD_1LE1LG_1LF0RB_0LA1RF_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1LE_---1LD_1RE1RG_1RF0LB_0RA1LF_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20355_11 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LA0LD_1RE0RF_1LB1RA_0LG---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_20355_12 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LA0LD_1RE0RF_1RA---_1LB1RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [0;1] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20355_13 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LA0LD_1RE1RF_1LB1RA_0LG---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20355_14 : ~halts (TM_from_str "1RB1RG_0LC1RE_0LD1LC_1RA1RB_0RD0RF_0LC0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
