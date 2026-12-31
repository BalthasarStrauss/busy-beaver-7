(* SBC7_13446.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13446) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_00 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RF_0LB1LD_0LG0RD_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_01 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RF_0LB1LD_1RA0LG_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_02 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RF_0LB1LD_1RA0RG_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_03 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RF_0LB1LD_1RG0RD_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_04 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RF_0LG1LD_1RA0RD_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_05 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RF_0LG1LD_1RA0RD_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_06 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RF_0LG1LD_1RA0RD_1LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_07 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RF_0LG1LD_1RA0RD_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_08 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RF_1LG1LD_1RA0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_09 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RG_0LB1LF_0RF1LD_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_10 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RG_0LB1LF_1LC---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_11 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RG_0LB1LF_1LC1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_12 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RE_1LC1RG_0LB1LF_1RE1LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_13 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RF_1LE1RG_1RD0RF_0LB1LD_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13446_14 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RG_1LE1RF_0RE1LC_1RA0RD_0LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
