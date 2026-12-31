(* SBC7_15313.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15313) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15313_00 : ~halts (TM_from_str "1RB1LA_1LC1RD_0LG1RA_0RG0RE_0RF1RD_1LE0RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15313_01 : ~halts (TM_from_str "1RB1LA_1LC1RD_0RD1LA_0RB0LE_1RF0LC_1RG---_1LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15313_02 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LA0RD_0LE0RB_1LG0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15313_03 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1LA_0RF0RE_0RD1RD_0RG0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15313_04 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1LB_0RA0LE_0LF0RD_0RB0LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_1RD1RB_0LA0RE_0RF0LD_0LB0RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15313_05 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1LB_0RA0LE_0LF0RD_0RB0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_1RD1RB_0LA0RE_0RF0LD_0LB0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15313_06 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LD1LB_0RA0LE_0LF0RD_0RB1LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC1LD_1RD1RB_0LA0RE_0RF0LD_0LB1RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15313_07 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LF0RD_0RF0RE_1RC1RD_1RA0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15313_08 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LF1LA_---0RE_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15313_09 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LF1LA_---1LE_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15313_10 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LF1RA_---0RE_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15313_11 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LF1RA_---1LE_0RF1RF_0RG0RE_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15313_12 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RA1LB_0LE0RB_1LG0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15313_13 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RC1LA_0LE0RB_1LG0RF_0RG---_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15313_14 : ~halts (TM_from_str "1RB1LA_1LC1RD_1RE1RD_1LA0RB_0LG1RF_1RC0LG_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
