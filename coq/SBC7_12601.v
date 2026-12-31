(* SBC7_12601.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12601) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12601_00 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RD_0RG1LE_1RF1RC_0RB0LA_1LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_12601_01 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD0LF_1RE0RA_1LC1RG_1LD1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C A [1] [1] [0;0] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12601_02 : ~halts (TM_from_str "1RB0LE_1RC0LF_0LD0LG_1RF0RE_0RD0RC_1LB1RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101001 d1a=- *)
Lemma sbc7_12601_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_0RD1RB_1RE1RA_1RF1LG_1LD---_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12601_04 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RD_1RE0RF_0LA1RF_1LA1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12601_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_1LA0RE_0RF1LD_1RA1RG_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_12601_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD0RA_0RF1RE_1LF---_1LB0LF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12601_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_1RE1LA_0RF0LB_1RA1RD_0RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12601_08 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD0RA_0RF0LA_1LD1RE_---0LG_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A B [0] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12601_09 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA0RF_0LA1RD_1LA0RE_1LF1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12601_10 : ~halts (TM_from_str "1RB0LF_0LB0RC_0LD1RF_1RE0LA_1LA0RG_0RE0LD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12601_11 : ~halts (TM_from_str "1RB0LF_0LB1RC_0RD---_1LE1RA_0LA1RD_1LG0RB_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12601_12 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD1LE_1LD1LC_1LA0RF_0LC0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD1RE_1RD1RC_1RA0LF_0RC0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12601_13 : ~halts (TM_from_str "1RB0LF_0LC---_1LE0LD_1RA1LC_1RF0RD_0RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12601_14 : ~halts (TM_from_str "1RB0LF_0LC0LF_0LA0RD_1RE1LB_1LB0RD_1LG---_1RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0RF_0RA0LD_1LE1RB_1RB0LD_1RG---_1LC0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
