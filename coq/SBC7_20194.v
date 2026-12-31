(* SBC7_20194.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20194) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20194_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0LG---_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20194_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0RG---_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20194_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_0RG---_0LG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20194_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_1LF1RG_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20194_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RD0RA_1RG---_0LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20194_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RB_0RF0RA_0LG0LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20194_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LF_1RA0RF_0RG0RA_0LF1LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20194_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0LF0RA_0RD1RF_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20194_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RD0LF_0RA1RF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20194_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RD0RF_1LC1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20194_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RD0RF_1LF1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20194_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RD0RF_1RE1RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20194_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD---_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20194_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_0RD---_0LG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20194_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA0RB_0RF0RA_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
