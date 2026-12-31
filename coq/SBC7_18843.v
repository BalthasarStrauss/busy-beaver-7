(* SBC7_18843.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18843) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18843_00 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_1RC0LB_---1LF_1RA0RC_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18843_01 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_1RC0LB_---1LF_1RA0RC_1LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18843_02 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_1RC0LB_0RB1LF_1RA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18843_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_1RC0LB_1LD1LF_1RA---_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18843_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_1RE0LB_---1LF_1RA1RC_1LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18843_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_0RE1LD_1RE1LG_---1LF_1RA1RD_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18843_06 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_1LE1LF_0RD0LB_0RB---_1LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18843_07 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_1RD1RE_1LF---_0RA0LB_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18843_08 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_1RD1RE_1LF---_0RB0LB_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18843_09 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_1RD1RE_1LF---_1LE0LB_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18843_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_1RD1RE_1LF---_1LF0LB_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18843_11 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_1RD1RE_1LF---_1RA0LB_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_18843_12 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_1RD1RE_1LF---_1RA0LB_0RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [0] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18843_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_1RD1RE_1LF---_1RA0LB_0RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18843_14 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RA0LD_1RD1RE_1LF---_1RA0LB_1LB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.
