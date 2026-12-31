(* SBC7_14529.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14529) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_00 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE---_0LF0RA_0RA0LG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_01 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE---_0LF0RC_0RA0LG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_02 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE---_0LF1LG_0RA0LG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_03 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE0RG_0LF0LB_0RA0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_04 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE0RG_0LF0RA_0RA0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_05 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE0RG_0LF0RC_0RA0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_06 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE1RC_0LF0LG_0RA0LD_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_07 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE1RC_0LF1LG_0RA0LD_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_08 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE1RC_0LF1LG_0RA0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_09 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE1RC_0LF1LG_0RA0LD_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_10 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE1RG_0LF0LB_0RA0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_11 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE1RG_0LF0RA_0RA0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_12 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD0RA_1LE1RG_0LF0RC_0RA0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14529_13 : ~halts (TM_from_str "1RB0RA_1RC1RF_0RD1LG_1LE1RC_0LF1LG_0RA0LD_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14529_14 : ~halts (TM_from_str "1RB0RA_1RC1RF_1LD0LC_1RA1LE_0LC0RD_---1RG_0LE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.
