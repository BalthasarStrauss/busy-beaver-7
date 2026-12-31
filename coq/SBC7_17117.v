(* SBC7_17117.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17117) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_00 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RC_0RG0RA_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_01 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RG_0RE0RA_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_02 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RG_0RE0RA_0LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_03 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RG_0RE0RA_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_04 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RG_0RE0RA_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_05 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RG_0RE0RA_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_06 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LC_1RA0RC_0RE0LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_07 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LC_1RA0RC_0RE0RG_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_08 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LC_1RA0RC_0RE0RG_1LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_09 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LC_1RA0RC_0RE0RG_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_10 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LC_1RA0RC_0RE0RG_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_11 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LC_1RA0RC_0RE0RG_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_12 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LC_1RA0RC_0RE0RG_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_13 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LC_1RA0RC_0RG0RA_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17117_14 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LC_1RA0RC_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
