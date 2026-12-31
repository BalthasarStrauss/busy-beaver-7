(* SBC7_15795.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15795) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15795_00 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RF_1RE0LD_0LA0RB_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_15795_01 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0LA_0LC1LE_0RF0LG_0RB1RE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15795_02 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RA0RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15795_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15795_04 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RG_1LE1LF_---0LA_1LA0RC_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LG_1RE1RF_---0RA_1RA0LC_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15795_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RG_1LE1LF_---0LA_1LG0RC_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LG_1RE1RF_---0RA_1RG0LC_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15795_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RG_1LE1LF_---0LA_1RG0RC_0LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LG_1RE1RF_---0RA_1LG0LC_0RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15795_07 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1LF_1LE0RG_1LB0LE_---1RG_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15795_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RF_1LB0RG_1LB0LE_0LG---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15795_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD1RF_1LE0RG_1LB0LE_0LG---_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15795_10 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LD---_1LE0LA_1RF0RA_0RB1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15795_11 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LD1LD_0LB0RE_1LF0RF_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RF_0RD1RD_0RB0LE_1RF0LF_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15795_12 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LD1LD_0LB0RE_1LF0RF_0LA1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RF_0RD1RD_0RB0LE_1RF0LF_0RA1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15795_13 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LD1LD_0LB0RE_1LF0RG_0LA---_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RF_0RD1RD_0RB0LE_1RF0LG_0RA---_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G D F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15795_14 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LD1LD_0LB0RE_1LF0RG_0LA---_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RF_0RD1RD_0RB0LE_1RF0LG_0RA---_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
