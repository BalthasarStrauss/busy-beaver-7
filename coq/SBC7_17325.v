(* SBC7_17325.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17325) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17325_00 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RE_1RC1LD_1LF1LC_1RA0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17325_01 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RE_1RC1LD_1LF1LC_1RA0RA_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17325_02 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LD_1LF0LE_0LE1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17325_03 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LF_1RA0RE_0LE1LF_1LD0LE_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17325_04 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RB_1LF0LE_0LE1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17325_05 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RB_1RA0RE_0LE1LF_1LD0LE_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17325_06 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RE_1LF0LE_0LE1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17325_07 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RE_1RA0RE_0LE1LF_1LD0LE_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17325_08 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RF_1RC0LE_1LD1RE_1RG0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17325_09 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RG_0LE1RD_1RA0RF_1LC0LG_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17325_10 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RG_0LE1RD_1RA0RF_1LC1RC_0RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17325_11 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RG_0LF0RE_1LC0LG_1RA0RE_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17325_12 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1RG_0LF0RE_1LC1RC_1RA0RE_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17325_13 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LC_1LE1RA_1LF0RA_1RD1RC_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17325_14 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LC_1LE1RA_1LF0RA_1RD1RC_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G D [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.
