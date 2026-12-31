(* SBC7_18142.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18142) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18142_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0LB_0RB0LG_1RF1RF_1RB0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D D E [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_18142_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD0RA_0RE1RB_0RF0RG_1LG1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C E [0] [1] [1;0;1] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18142_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LG_0LE1RE_1RA0RC_1RE1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_18142_03 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LD_0LE0LB_1RA0RF_1LD---_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_18142_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LF_0RE1RC_---1RF_1RB1LD_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G F [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18142_05 : ~halts (TM_from_str "1RB0LC_1LA1LE_1LD---_1LA0RG_1RF1LE_1RD1RG_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18142_06 : ~halts (TM_from_str "1RB0LC_1LA1RC_0RD0RF_1RE---_1RF0LF_0RA1LG_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_18142_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_1RE0RF_0LC0RA_1RA1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18142_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RF_1RE1RF_0RA0RD_0LG0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18142_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RF_1RE1RG_0RA0RD_0LA---_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18142_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RF_1RE1RG_0RA0RD_0LG---_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18142_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RG_1RE---_0RA0RF_1RE1RG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18142_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0RA0RF_1RG0RG_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18142_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE---_0RA0RF_1RG0RG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18142_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1RB_1RE1RG_1RF0RD_1LF0LA_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
