(* SBC7_14528.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14528) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_00 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD0RA_0LE0RA_0RA0LF_1LD1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14528_01 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD1LF_1LB---_1LA0LC_1RA1RG_0RE1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_02 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LB_1LE---_0LF0LB_0RA0LG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_03 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LB_1LE---_0LF0RA_0RA0LG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_04 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LB_1LE---_0LF1LG_0RA0LG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_05 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LB_1LE0RG_0LF0LB_0RA0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_06 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LB_1LE0RG_0LF0RA_0RA0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_07 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LB_1LE1RC_0LF0LG_0RA0LD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_08 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LB_1LE1RC_0LF1LG_0RA0LD_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_09 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LB_1LE1RC_0LF1LG_0RA0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_10 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LB_1LE1RC_0LF1LG_0RA0LD_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_11 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LB_1LE1RG_0LF0LB_0RA0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_12 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LB_1LE1RG_0LF0RA_0RA0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_13 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0LG_1LE1RC_0LF0LG_0RA0LD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14528_14 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE---_0LF0LB_0RA0LG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
