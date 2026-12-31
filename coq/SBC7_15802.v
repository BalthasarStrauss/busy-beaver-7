(* SBC7_15802.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15802) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15802_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RD_0LE0RA_1LA1RF_0RG---_0RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15802_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC0LC_0RF0RA_0RG0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15802_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC0RA_0RF0RA_0RG0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15802_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC0RA_0RF0RF_1RB1RG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15802_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC0RA_0RG1RF_0LD---_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15802_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RA_0RG0LC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15802_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RA_0RG0LC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15802_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RA_0RG0LF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15802_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RA_0RG0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15802_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RA_1RG0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15802_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_0RF0RG_0RC0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15802_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LC1LE_1RF0RA_1RG0LA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_15802_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_0LF0LC_0RD0RA_0RG1RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15802_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RF0LC_0RD0RA_0RG1LD_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_15802_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RE_1RF0LC_0RD0RA_1LA0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.
