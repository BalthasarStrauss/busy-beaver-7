(* SBC7_17116.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17116) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_00 : ~halts (TM_from_str "1RB1RF_0LC---_0LA1LD_1RE1LC_1RA1LE_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_01 : ~halts (TM_from_str "1RB1RF_0LC---_0LB1LD_1LE0LB_1RA0RG_0RE0RA_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_02 : ~halts (TM_from_str "1RB1RF_0LC---_0LB1LD_1LE0LB_1RA0RG_0RE0RA_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_03 : ~halts (TM_from_str "1RB1RF_0LC---_0LB1LD_1LE0LC_1RA0RC_0RG0RA_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_04 : ~halts (TM_from_str "1RB1RF_0LC---_0LB1LD_1LE0LE_1RA0RC_1RG0RA_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_05 : ~halts (TM_from_str "1RB1RF_0LC---_0LB1LD_1LE0RG_1RA0RC_0RG0RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_06 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RC_0RE0LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_07 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RC_0RE0RG_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_08 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RC_0RE0RG_1LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_09 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RC_0RE0RG_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_10 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RC_0RE0RG_1RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_11 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RC_0RE0RG_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_12 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RC_0RG0RA_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_13 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RC_0RG0RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17116_14 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0LB_1RA0RC_0RG0RA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
