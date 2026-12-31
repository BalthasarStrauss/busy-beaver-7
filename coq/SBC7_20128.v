(* SBC7_20128.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20128) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20128_00 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RE_0LB0LA_1RF1RC_0RC0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20128_01 : ~halts (TM_from_str "1RB1RC_1RC0RB_1LD0RE_0RA0LE_1RB1LF_0RF0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20128_02 : ~halts (TM_from_str "1RB1RC_1RC0RC_1RD1RG_1LD0LE_---1LF_0LA1LF_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20128_03 : ~halts (TM_from_str "1RB1RC_1RC0RD_0LD1RE_---1RE_1RF0RB_1LF0LG_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_20128_04 : ~halts (TM_from_str "1RB1RC_1RC0RE_0LD1RG_0RF1LE_1LF0LE_1RF0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LE_0RD1LG_0LF1RE_1RF0RE_1LF0RC_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_20128_05 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RA_---0LE_1LD1LF_0LA1RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_20128_06 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RA_---0LE_1LD1LF_0LA1RG_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20128_07 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RA_0LA0LE_1RE1LD_0RC1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;1;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20128_08 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RD_0RB0LE_0LG1LD_0LD---_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20128_09 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1RD_0RB0LE_0LG1LD_1RC---_1RA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=11 *)
Lemma sbc7_20128_10 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RA_1RC0LE_1LD1LF_0LA---_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20128_11 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RE_0RA0LE_1RB1LF_0RF0LC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20128_12 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RE_0RA0LE_1RB1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20128_13 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RE_0RA0LE_1RB1LF_0RF0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20128_14 : ~halts (TM_from_str "1RB1RC_1RC0RG_1RD0RA_1LE1LC_1RC0LF_1LE0LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
