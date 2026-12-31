(* SBC7_18882.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18882) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18882_00 : ~halts (TM_from_str "1RB0RB_1RC1RD_1RD---_1RE0RA_0LE0LF_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18882_01 : ~halts (TM_from_str "1RB0RB_1RC1RE_0RD---_1LE1LA_1RF0RA_0LF0LG_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18882_02 : ~halts (TM_from_str "1RB0RB_1RC1RE_0RD---_1RE1LA_1RF0RA_0LF0LG_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18882_03 : ~halts (TM_from_str "1RB0RB_1RC1RE_1RD---_0LB1RE_1RF0RA_0LF0LG_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18882_04 : ~halts (TM_from_str "1RB0RB_1RC1RE_1RD---_0LD1RE_1RF0RA_0LF0LG_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18882_05 : ~halts (TM_from_str "1RB0RB_1RC1RE_1RD---_0RE1RE_1RF0RA_0LF0LG_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18882_06 : ~halts (TM_from_str "1RB0RB_1RC1RE_1RD---_1LA1RE_1RF0RA_0LF0LG_0LB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18882_07 : ~halts (TM_from_str "1RB0RB_1RC1RE_1RD0RG_1LE0RB_1RD0LF_1LE0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18882_08 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RA1RF_0RG0RA_1LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18882_09 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RA1RF_0RG0RA_1LD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18882_10 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RA1RF_0RG0RA_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18882_11 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RE1RF_0RG0RA_0LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18882_12 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RE1RF_0RG0RA_0LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18882_13 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RE1RF_0RG0RA_1LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18882_14 : ~halts (TM_from_str "1RB0RB_1RC1RF_0LD---_0LE1LD_1RE1RF_1RG0RA_0LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
