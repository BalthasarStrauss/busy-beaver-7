(* SBC7_15325.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15325) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15325_00 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA0RD_0RE0LE_1LF0LA_0RG0RF_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15325_01 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA0RD_0RE0LE_1LF0LA_1RG0RF_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15325_02 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA1RF_0RF0LE_0RF1LD_1LG0RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15325_03 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD1LE_0LF0LC_0LA0RE_0LG0LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD1RE_0RF0RC_0RA0LE_0RG0RD_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15325_04 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD1LE_0LF0LC_0LA0RE_1LG0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD1RE_0RF0RC_0RA0LE_1RG0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15325_05 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LD1LE_0LF0LC_0LA0RE_1LG0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC1LD_1RD1RE_0RF0RC_0RA0LE_1RG0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat C C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15325_06 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LA_1LB0RG_0LC0RF_1LE1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15325_07 : ~halts (TM_from_str "1RB1LA_1RC1RE_0RD0LA_1LB0RG_0LC0RF_1LE1RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15325_08 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD---_1LE1RA_0RG0RF_0RE1RE_0RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15325_09 : ~halts (TM_from_str "1RB1LA_1RC1RE_1LD0LG_---1LA_1RG1LF_0RC0LD_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15325_10 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0RE_0LA---_0RF0LF_1LG0LA_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15325_11 : ~halts (TM_from_str "1RB1LA_1RC1RE_1RD0RE_0LA---_0RF0LF_1LG0LA_0RF0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15325_12 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD---_1RE1RC_1LA0LA_0LE0RG_1LF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_15325_13 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RB_1RE0LE_1LD1LA_0RG1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=1 d0=101 d1=111 d1a=11 *)
Lemma sbc7_15325_14 : ~halts (TM_from_str "1RB1LA_1RC1RF_1RD0LD_1LC1LE_0LE1LA_---1RG_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat A G B [1] [1] [1;1] [1] [1;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
