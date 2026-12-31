(* SBC7_16647.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16647) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16647_00 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE1LA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16647_01 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0LE_1LE0RF_0LB1LB_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16647_02 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0LE_1LE0RF_0LB1LB_0RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16647_03 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0LE_1LE0RF_0LB1LE_0RA0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16647_04 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0LE_1LE0RF_0LB1LE_0RA0RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16647_05 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0LF_1LE1RG_0LB0RF_0RD---_0RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16647_06 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RF_1LE0LG_0LB0RF_0LD0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16647_07 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RF_1LE0LG_0LB0RG_0LD---_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16647_08 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RF_1LE1LG_0LB0RG_0LD---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16647_09 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RF_1LE1RG_0LB0LG_0LD---_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16647_10 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RF_1LE1RG_0LB1LC_0LD0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16647_11 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD0RF_1LE1RG_0LB1LC_0LD0RE_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16647_12 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_0RE1RG_1LA---_0LB0LG_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16647_13 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1LE0RG_0LB---_0LD1LB_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16647_14 : ~halts (TM_from_str "1RB1RB_1RC0LC_0RD1LF_1LE0RG_0LB---_0LD1LB_0RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G B [0] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;0] 15000%N. Qed.
