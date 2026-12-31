(* SBC7_20331.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20331) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20331_00 : ~halts (TM_from_str "1RB1RF_1RC0LA_1RD0RG_1LE0RB_0RF0LE_0LD1LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20331_01 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD---_0LE0LA_0RF1LE_0RA0LG_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20331_02 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD---_0LE0RA_0RF1LE_0RA0LG_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20331_03 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LB1LD_1LE0LC_1RA0RC_1RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_20331_04 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD---_1LG1LE_1RD0RA_1LD0RE_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD---_1RG1RE_1LD0LA_1RD0LE_0RB1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G B [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20331_05 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RF_1LE1RD_1RA0LB_0RA0LG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_20331_06 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RF_1LE1RD_1RA0LB_0RA0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_20331_07 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RF_1LE1RD_1RA0LB_0RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20331_08 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RF_1LE1RD_1RA0LB_0RG0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20331_09 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RF_1LE1RD_1RA0LF_0RA0LG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20331_10 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RF_1LE1RD_1RA0LF_0RG0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G F [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20331_11 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RF_1LE1RD_1RA0LF_1RB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_20331_12 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RG_1LE1RD_1RA0LB_0RA---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20331_13 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0RF_1LE1RB_0LB0RA_0LG---_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20331_14 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0RF_1LE1RB_0LB1LA_0LD0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
