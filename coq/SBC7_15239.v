(* SBC7_15239.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15239) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15239_00 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1LE_1RE0LE_0RB1LF_0LD0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15239_01 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RA_---0LE_0LF1LE_1RB1RA_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15239_02 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RA_---0LE_0LF1LE_1RB1RF_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15239_03 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LB1RA_---0LE_0LF1LE_1RF1RA_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15239_04 : ~halts (TM_from_str "1RB0RG_1RC1RD_1RD---_0RE0RA_0LF0LF_0LA1RF_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15239_05 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD---_1LE0RC_1LA1RF_0RA1LF_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_15239_06 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD---_1LE1LE_1LA1RF_0RA1LF_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E F G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15239_07 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0LD_1RE1LE_0RG0LF_0LC---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15239_08 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0LD_1RE1LE_0RG0LF_0LC---_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15239_09 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0LG_1RE1LE_0RG0LF_0LC---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15239_10 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0RA_1RE0LD_1LF1RC_1LD1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15239_11 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0RF_1RE1LE_0RG0LF_0LC---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15239_12 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD0RF_1RE1LE_0RG0LF_0LC---_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_15239_13 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD1LC_1RA1LC_0RB1RF_0LG1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15239_14 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD1RA_1LE0RC_1RC1LF_1RD0LF_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.
