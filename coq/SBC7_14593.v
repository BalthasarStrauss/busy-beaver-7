(* SBC7_14593.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14593) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14593_00 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_1RG0RA_0LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14593_01 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_1RG0RA_0LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14593_02 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD---_0LE1RF_0LB1LE_1RG0RA_1LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14593_03 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD0LG_0LE1RF_0LB1LE_0RC0RA_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14593_04 : ~halts (TM_from_str "1RB0RB_1RC1RF_1RD0LG_0LE1RF_0LB1LE_0RC0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14593_05 : ~halts (TM_from_str "1RB0RB_1RC1RG_0LD0RF_1LE1RD_1RC0LD_1LA---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14593_06 : ~halts (TM_from_str "1RB0RB_1RC1RG_0LD1RF_1LE1RD_1RC0LD_1RG---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14593_07 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_0LE0LE_0LF1LE_1RF1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14593_08 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_0LE0RF_1RD1LE_1LA1LD_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14593_09 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_0LE0RF_1RD1LE_1LA1LD_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14593_10 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_0LE1LA_1LF0LE_0LB1LF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14593_11 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_1LE0LD_0LF1LE_1RF1RG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14593_12 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_1RE0LF_0LD0RA_0LB1LF_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14593_13 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD---_1RE0LF_0LD1LB_0LB1LF_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14593_14 : ~halts (TM_from_str "1RB0RB_1RC1RG_0RD0LE_0LE1LA_1LF---_0LB1LF_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
