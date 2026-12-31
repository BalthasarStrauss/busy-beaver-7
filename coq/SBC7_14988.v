(* SBC7_14988.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14988) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14988_00 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LD1RG_1RE1LD_0LB1RF_1RA1LB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14988_01 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LD1RG_1RE1LD_1LB1RF_1RA1LB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14988_02 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LD1RG_1RE1LD_1LE1RF_1RA1LB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14988_03 : ~halts (TM_from_str "1RB0RF_0RC0LD_0RD0RG_1RE1LD_0LB1RF_1RA1LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14988_04 : ~halts (TM_from_str "1RB0RF_0RC0LD_0RD1RG_1RE1LD_0LB1RF_1RA1LB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14988_05 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA---_0LE1LD_1RE1RA_1RA0RG_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14988_06 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA---_0LE1LD_1RE1RA_1RA0RG_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14988_07 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA---_0LE1LD_1RE1RA_1RA1RG_0LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14988_08 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA---_0LE1LD_1RE1RA_1RA1RG_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14988_09 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA---_0LE1LD_1RE1RA_1RA1RG_1LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14988_10 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA---_0LE1LD_1RE1RA_1RA1RG_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14988_11 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA---_0LE1LD_1RE1RA_1RG0RG_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14988_12 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LA1RG_1LE0RD_0LA0RB_0LD---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14988_13 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LC1RB_0LE1LD_1RE1RA_1RA0RG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14988_14 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LC1RB_0LE1LD_1RE1RA_1RA1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
