(* SBC7_20275.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20275) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_00 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA0RC_0RG0RA_0LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_01 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA0RC_0RG0RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_02 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA0RG_0RE0RA_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_03 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LB_1RA1LE_0RG0RA_0LC0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_04 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LG_1RA0RC_0RG0RA_0LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_05 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LG_1RA0RC_1RE0RA_1RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_06 : ~halts (TM_from_str "1RB1RF_0LC---_0RE1LD_1LE0LG_1RA0RG_0RC0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20275_07 : ~halts (TM_from_str "1RB1RF_0LC---_0RF0LD_1LE1LC_1RA1RC_1RG0RB_1LC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_08 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0LB_1RA0RC_0RE0RA_0LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_09 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0LB_1RA0RC_0RG0RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_10 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0LC_1RA0RC_0RE0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_11 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0LC_1RA0RC_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_12 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0LC_1RA0RG_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_13 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0LG_1RA0RC_0RE0RA_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20275_14 : ~halts (TM_from_str "1RB1RF_0LC---_0RG1LD_1LE0RG_1RA0RC_0RE0RA_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
