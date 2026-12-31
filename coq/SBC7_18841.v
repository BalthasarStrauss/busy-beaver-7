(* SBC7_18841.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18841) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18841_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_0RE0LD_1RD0LB_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18841_01 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_---0RA_0RG0LB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18841_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_0RB0RA_0RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18841_03 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_0RG0RA_0RD0RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18841_04 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_0RG0RA_0RD0RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18841_05 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_1LD0RA_0RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18841_06 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_1RG0RA_0RD0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18841_07 : ~halts (TM_from_str "1RB0RA_1LC1RF_1RE1LD_1RC0LB_1RG0RA_0RD0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18841_08 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1LC_0LF1RC_1LG0RF_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18841_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1LC_0LF1RC_1LG0RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18841_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1LC_0LF1RG_1LG0RF_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18841_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1LC_0LF1RG_1LG0RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18841_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1LC_1RF1RC_0LC1RA_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18841_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1LC_1RF1RC_0LD1RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18841_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_---0LD_1LE1LG_1LF0RF_1RC0LB_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
