(* SBC7_20272.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20272) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20272_00 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE1RF_1RA0RD_0RG0RE_1RB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20272_01 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE1RF_1RA0RD_1RG0RE_0LC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_02 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LD_1LE0LG_1RA0RG_0RE0RA_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_03 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LB_1RA0RC_0RE0LG_0RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_04 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LB_1RA0RC_0RE0RG_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_05 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LB_1RA0RC_0RE0RG_1LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_06 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LB_1RA0RC_0RE0RG_1RB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_07 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LB_1RA0RC_0RE0RG_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_08 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LB_1RA0RC_0RG0RA_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_09 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LB_1RA0RC_0RG0RA_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_10 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LB_1RA0RG_0RE0RA_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_11 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LG_1RA0RC_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_12 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LG_1RA0RC_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_13 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LG_1RA0RC_1RE0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20272_14 : ~halts (TM_from_str "1RB1RF_0LC---_0LF1LD_1LE0LB_1RA0RC_0RG0RA_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
