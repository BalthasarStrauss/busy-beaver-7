(* SBC7_18834.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18834) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18834_00 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE1LG_0LF1RC_1LC0RF_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18834_01 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE1LG_0LF1RG_1LC0RB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18834_02 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE1LG_0LF1RG_1LC0RC_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18834_03 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE1LG_0LF1RG_1LC0RF_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18834_04 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE1LG_1LF0RF_0RF0LB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18834_05 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE1LG_1LF1RC_0RF0LB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_18834_06 : ~halts (TM_from_str "1RB0RA_1LC1RC_0RA0LD_1LE1LG_1LF1RG_0RF0LB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18834_07 : ~halts (TM_from_str "1RB0RA_1LC1RC_1LD0LB_1RA1RE_1RB0RF_0RE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B E [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_18834_08 : ~halts (TM_from_str "1RB0RA_1LC1RC_1RE0RD_1LE0RD_0LF0RA_0RA1LG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18834_09 : ~halts (TM_from_str "1RB0RA_1LC1RD_1LA0LB_0RE0RA_0RF0LF_0RG1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A E [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18834_10 : ~halts (TM_from_str "1RB0RA_1LC1RD_1RA1LD_0LE0RC_1LC1RF_0RG---_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A C [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_18834_11 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LE0LD_1LC1RG_0RA0RF_1RA---_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_18834_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_0LG0LD_0LE1RF_0LF0RB_1RA1LB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_18834_13 : ~halts (TM_from_str "1RB0RA_1LC1RE_0RA0LD_1LE1LF_1RD1RC_---0LG_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A E [0] [0] [1;0;1] [0] [0;1;1;1;0;0] [1;1;1;1;0;0] [1;0;1;1;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_18834_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_0RA0LD_1LE1LG_1LF1RC_1RA0LB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A B [0] [0] [1;1;0] [0] [1;1;1;0;0;0] [1;1;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;0] 15000%N. Qed.
