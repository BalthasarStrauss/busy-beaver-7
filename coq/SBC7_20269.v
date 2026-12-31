(* SBC7_20269.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20269) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20269_00 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0LD_1RE0RB_---1RF_1RG0RA_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20269_01 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0LG_1RE0RB_1LC1RF_0RD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20269_02 : ~halts (TM_from_str "1RB1RF_0LB1RC_0LC1LD_1LE0LC_1RA0RC_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_20269_03 : ~halts (TM_from_str "1RB1RF_0LB1RC_0RD1LF_1LE1RA_0LA0LC_0LE1RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A C [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20269_04 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1LE0LB_1RA0RC_0RG0RA_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20269_05 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1LE0LB_1RA0RG_0RE0RA_0LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20269_06 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1LE1LF_1RA0RC_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20269_07 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1LE1LF_1RA1LE_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20269_08 : ~halts (TM_from_str "1RB1RF_0LC---_0LA1LD_1LE0LB_1RA0RC_0RG0RA_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20269_09 : ~halts (TM_from_str "1RB1RF_0LC---_0LA1LD_1LE0LB_1RA0RG_0RE0RA_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20269_10 : ~halts (TM_from_str "1RB1RF_0LC---_0LB1LD_1LE0LB_1RA0RG_0RE0RA_1LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20269_11 : ~halts (TM_from_str "1RB1RF_0LC---_0LB1LD_1LE0LC_1RA0RC_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20269_12 : ~halts (TM_from_str "1RB1RF_0LC---_0LB1LD_1LE0LC_1RA0RC_1RG0RG_1RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20269_13 : ~halts (TM_from_str "1RB1RF_0LC---_0LB1LD_1LE0LG_1RA0RG_0RE0RA_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20269_14 : ~halts (TM_from_str "1RB1RF_0LC---_0LB1LD_1LE0LG_1RA0RG_0RE0RA_0RC1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
