(* SBC7_17152.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17152) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17152_00 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LC1LD_1LE0LB_1RA0RC_0RE1LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17152_01 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LC1LD_1LE0LC_1RA0RC_0RE1LB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17152_02 : ~halts (TM_from_str "1RB1RF_0LC1RG_0LE1LD_1LE0LB_1RA0RC_1LB0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17152_03 : ~halts (TM_from_str "1RB1RF_0LC1RG_0RE1LD_1LE0LB_1RA0RC_0RB0RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17152_04 : ~halts (TM_from_str "1RB1RF_0LC1RG_1LB1LD_1LE0LC_1RA0RC_0RE0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110001 d1=110010 d1a=- *)
Lemma sbc7_17152_05 : ~halts (TM_from_str "1RB1RF_0LC1RG_1LD1RC_1LE0LB_1RF0RA_0RA0RF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D A [0] [0] [0;1;0] [0] [1;1;0;0;0;1] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17152_06 : ~halts (TM_from_str "1RB1RF_0LC1RG_1LF1LD_1LE0LB_1RA0RC_0LB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17152_07 : ~halts (TM_from_str "1RB1RF_0RC---_0LC1LD_1LE0LB_1RA0RC_0RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17152_08 : ~halts (TM_from_str "1RB1RF_0RC---_0LC1LD_1LE0LB_1RA0RC_0RG0RA_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17152_09 : ~halts (TM_from_str "1RB1RF_0RC---_0LC1LD_1LE0LC_1RA0RC_0RG0RA_1LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17152_10 : ~halts (TM_from_str "1RB1RF_0RC---_0LC1LD_1LE0RG_1RA0RC_0RG0RA_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17152_11 : ~halts (TM_from_str "1RB1RF_0RC---_0LC1LD_1LE1LF_1RA0RC_0RG0RA_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17152_12 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LD_0LE1LD_1RE1RF_1RC0RG_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17152_13 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0LD_0LE1LD_1RG1RF_1RC0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17152_14 : ~halts (TM_from_str "1RB1RF_0RC---_0LD0RD_1RE0LA_0RF0LE_1LG1RA_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
