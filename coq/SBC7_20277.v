(* SBC7_20277.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20277) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20277_00 : ~halts (TM_from_str "1RB1RF_0LC---_1RA1LD_1LE0LB_1RA0RC_0RG0RA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20277_01 : ~halts (TM_from_str "1RB1RF_0LC---_1RA1LD_1LE0LB_1RA0RG_0RE0RA_0LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20277_02 : ~halts (TM_from_str "1RB1RF_0LC---_1RA1LD_1LE0LG_1RA0RG_0RE0RA_0LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20277_03 : ~halts (TM_from_str "1RB1RF_0LC---_1RD1LC_1RA1LE_0RA0LC_0RD0RG_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20277_04 : ~halts (TM_from_str "1RB1RF_0LC---_1RE0LD_1LB1LC_1RA1LE_1RG0RG_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20277_05 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_0LC1LD_1RA1RF_0RE0RG_0LB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20277_06 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_0LC1LD_1RA1RF_0RE0RG_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20277_07 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_1LE0RE_0RA1RF_0RG0LF_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F C [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20277_08 : ~halts (TM_from_str "1RB1RF_0LC---_1RF0LD_1LE0RC_1LC0LB_1LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LF0RD_1RE0LC_1RC0RB_1RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20277_09 : ~halts (TM_from_str "1RB1RF_0LC---_1RF1LD_1LE0RE_0LC1RG_0RD0LB_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC---_1LF1RD_1RE0LE_0RC1LG_0LD0RB_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20277_10 : ~halts (TM_from_str "1RB1RF_0LC---_1RG1LD_1LE0LB_1RA0RC_0RE0RA_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20277_11 : ~halts (TM_from_str "1RB1RF_0LC---_1RG1LD_1LE0LC_1RA0RC_0RE0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20277_12 : ~halts (TM_from_str "1RB1RF_0LC---_1RG1LD_1LE0LC_1RA0RC_0RE0RA_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20277_13 : ~halts (TM_from_str "1RB1RF_0LC0LB_0RG1LD_1LE0LB_1RA0RC_0RE0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20277_14 : ~halts (TM_from_str "1RB1RF_0LC0LB_0RG1LD_1LE0LB_1RA0RC_0RE0RA_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
