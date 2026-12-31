(* SBC7_20255.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20255) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20255_00 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LB1LC_1RF1RE_0LC---_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20255_01 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LB1RA_1LB1LD_1RF0RF_0LG0RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20255_02 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LB1RA_1LB1LD_1RF0RF_0RG0RA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20255_03 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LB1RA_1LB1LD_1RF0RF_1LG0RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20255_04 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LB1RA_1LB1LD_1RF0RG_1LB0RA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20255_05 : ~halts (TM_from_str "1RB1RE_1RC0LD_0LB1RE_0LA1LD_1RB0RF_1RA0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20255_06 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB1LA_1LF0RE_1RC0RE_1LB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RD_1RB1RA_1RF0LE_1LC0LE_1RB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20255_07 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB1LA_1RE0LC_1RF0RA_1RG1LF_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20255_08 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB1RE_0LA1LD_1RB0RF_1RA0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20255_09 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD---_0LA1RE_1LB0RF_1RD1RG_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20255_10 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0LA_1LB0LE_0RG0RF_0LC---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20255_11 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0RG_1LB0LE_0RG0RF_0LC---_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_20255_12 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0RG_1LB0LE_0RG0RF_0LC---_1RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20255_13 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD0RF_0LB0LA_1LD---_1RG1RC_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20255_14 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1LF_---0LA_0LC0RG_0LB0RE_0LA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD1RF_---0RA_0RC0LG_0RB0LE_0RA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
