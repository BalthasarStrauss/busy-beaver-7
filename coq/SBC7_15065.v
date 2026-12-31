(* SBC7_15065.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15065) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15065_00 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RA_0LE1LD_1RB1RA_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15065_01 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RA_0LE1LD_1RB1RE_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15065_02 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RE_0RE1LD_1RA1LB_0LD0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15065_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RE_0RE1LD_1RA1LB_0LD0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15065_04 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RE_0RE1LD_1RA1LB_0LD1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15065_05 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RE_0RE1LD_1RA1LB_1RA0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15065_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RE_0RE1LD_1RA1LB_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15065_07 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RE_0RE1LD_1RA1LB_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15065_08 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RE_1LB1RD_1RA---_1RA0RG_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15065_09 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RE_1LB1RD_1RA---_1RA1RG_0LB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15065_10 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RE_1LB1RD_1RA---_1RA1RG_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15065_11 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RE_1RC1LD_1RA1LB_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15065_12 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RE_1RC1LD_1RA1LB_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15065_13 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RF_---0LE_1LB1RE_1RG1RA_1LC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15065_14 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LB1RF_1RC0LE_1LD1RE_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
