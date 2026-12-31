(* SBC7_20292.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20292) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_20292_00 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RC1LD_0LE0RA_1LB0RD_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_20292_01 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RC1LD_0LE0RA_1LB0RG_0RD0RE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_20292_02 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RC1LD_0LE0RA_1LB0RG_0RD0RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_20292_03 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RC1LD_0LE0RA_1LB0RG_0RD0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_20292_04 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RC1LD_0LE0RA_1LB1LB_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=0001 d1a=01 *)
Lemma sbc7_20292_05 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RC1LD_0LE0RA_1RD1LB_0RD0RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [0;1] [1] [1;0;0;1] [0;0;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20292_06 : ~halts (TM_from_str "1RB1RF_0LC1RF_1RG1LD_1LE0LB_1RA0RC_0RE0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20292_07 : ~halts (TM_from_str "1RB1RF_0LC1RG_---0LD_1LE1RD_1RA0LD_1RG0RB_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20292_08 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LB1LD_1LE0LG_1RA0RC_0RE0RA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20292_09 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LC1LD_1LE0LB_1RA0RC_1LB0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20292_10 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LC1LD_1LE0LC_1RA0RC_1LB0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20292_11 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LC1LD_1LE0RF_1RA0RC_0RE1LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20292_12 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LE1LD_1LE0LB_1RA0RC_0RE1LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20292_13 : ~halts (TM_from_str "1RB1RF_0LC1RG_1LA1LD_1LE0LB_1RA0RC_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20292_14 : ~halts (TM_from_str "1RB1RF_0LC1RG_1LA1LD_1LE0LG_1RA0RC_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
