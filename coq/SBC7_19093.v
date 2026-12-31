(* SBC7_19093.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19093) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19093_00 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD0LF_0LE0RA_1RB0LB_0RG---_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19093_01 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD0LF_0LE0RA_1RB0LB_0RG---_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19093_02 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD0RG_0LE1RA_1RC0LB_0LB1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19093_03 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD0RG_0LE1RA_1RC0LB_1LD1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19093_04 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1LF_0LE0RA_1RB0LB_0RG---_0LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19093_05 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1LF_0LE0RA_1RB0LB_0RG---_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19093_06 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1LF_0LE0RA_1RB0LB_0RG---_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19093_07 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1LF_0LE0RA_1RB0LB_0RG---_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19093_08 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RA_0LE0RA_1RB0LB_0RG---_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B G [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19093_09 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RA_0LE0RG_1RB0RF_0LG---_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19093_10 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RA_0LE1LC_1RB0LB_0RG0RB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19093_11 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LF_0RC0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19093_12 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB0LF_0RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19093_13 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RB1RF_0LG---_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19093_14 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LD1RE_0LE0RA_1RF0LF_0RC1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
