(* SBC7_19346.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19346) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19346_00 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_---0LA_0RC0RF_1RD0RG_1LG1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E G [1] [1] [0] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19346_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RE_1RG0LA_0RC0RF_1RD0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19346_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1RF_0RC0LE_1RB0LA_1RD0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19346_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_0LD0RB_0RE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19346_04 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_0RB0RB_0RE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19346_05 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_1LF0RB_0RE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19346_06 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_1LG0RB_0RE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_19346_07 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LB0RF_0LA1RE_1RA0RB_0RE1RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F B [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19346_08 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD---_0RF0LE_1RF1LA_0RG0RF_1RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19346_09 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_1LA0LA_0RC0RF_1RG0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19346_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_1LA0LA_0RC0RF_1RG0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19346_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RE_1LA0LA_1RD1RF_0RC0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19346_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LA---_0RC0RG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19346_13 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LD---_0RC0LG_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19346_14 : ~halts (TM_from_str "1RB1LA_1RC1LD_1RD1RF_1RE0LA_0LD0RF_0RC1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
