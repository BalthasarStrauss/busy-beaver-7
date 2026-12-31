(* SBC7_19117.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19117) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19117_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG---_1LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19117_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG---_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19117_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG---_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19117_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG---_1LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19117_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG---_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19117_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG---_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19117_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_0RG---_1RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19117_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LB_1LG---_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19117_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_0RG---_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19117_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_0RG---_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19117_10 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_0RG---_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19117_11 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_0RG---_1LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19117_12 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_0RG---_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19117_13 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LC_1LG---_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19117_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_0LB1LA_1RA0LG_0RB---_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
