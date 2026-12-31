(* SBC7_20407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_20407_00 : ~halts (TM_from_str "1RB1RG_1LC1RG_1RF0RD_1LE0LD_0LB0LB_0RA0RF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G F [1] [1] [0;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20407_01 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0LD_1LF0LE_0LE1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20407_02 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0LD_1LF0LE_0LE1LD_1RA1LF_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20407_03 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0LD_1RA0RE_0LE1LF_1LD0LE_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20407_04 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0LF_1LF0LE_0LE1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20407_05 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0LF_1RA0RE_0LE1LF_1LD0LE_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20407_06 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RD_1RA0LE_0LF1RF_1LD0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_20407_07 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RD_1RA0LE_0LF1RF_1LD0RE_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20407_08 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RD_1RA0LE_0LF1RF_1LD1LD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20407_09 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RD_1RA0LE_0LF1RF_1LD1LD_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20407_10 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RE_1LE0RC_1RA0LF_0LD1RD_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [0] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20407_11 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RE_1LE1LE_1RA0LF_0LD1RD_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [0] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_20407_12 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RF_1LF0RE_0LD1RD_1RA0LE_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [0] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20407_13 : ~halts (TM_from_str "1RB1RG_1RC---_0LD0RF_1LF0RE_0LD1RD_1RA0LE_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20407_14 : ~halts (TM_from_str "1RB1RG_1RC---_0LD1LD_1LF0LE_1RC1LD_1RA0RE_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
