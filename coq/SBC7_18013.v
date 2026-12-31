(* SBC7_18013.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18013) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18013_00 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RE1LD_0LB0LG_1LF0RA_0RE0RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G B E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_18013_01 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1RE_1RD1RE_1LA0RF_1RC1RG_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18013_02 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1LG_1LE1RA_0LF0LC_1RC0LA_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18013_03 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD0LC_1LE1RF_0LB0RB_1RG0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18013_04 : ~halts (TM_from_str "1RB0LC_1RC0LA_0RD1LF_1LE1RA_0LB0RG_0RA0RE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18013_05 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LD0RE_1LB1RD_1RF1RC_---0RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_18013_06 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1RG_1RB0LE_1RE1RF_1LA---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18013_07 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE0RD_0RA0RF_1RG---_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18013_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0RB_0LF0RE_1LC1RA_1LG0RE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_18013_09 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD0RB_0LE1RD_1LG0RF_1LC1RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_18013_10 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RE_1LA1RD_0RF1RG_0RB0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18013_11 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD0LC_1RE1RA_1LF0RA_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18013_12 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RF_0LA1LE_---0RC_1RG1LA_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18013_13 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD1RG_0LA0RB_1LF0RC_1LA0RA_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18013_14 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1RF_0LA1LE_---0RA_1RG0RC_0RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
