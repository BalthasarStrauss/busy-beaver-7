(* SBC7_18618.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18618) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18618_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_0RA0RG_1LA1RE_1LB1RD_1RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18618_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1RE0RB_0LA1RF_1LA1RG_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F D [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_18618_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0LF_0LA0LE_1RE1LD_0RG---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;1;0;1] [0;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18618_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0LG_0RA---_1LA1RE_1RG1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18618_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0LG_0RA0RF_1LA1RE_1RD1RC_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18618_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RF_0RA0RF_1LA1RE_1RD1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18618_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC0LF_0RC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18618_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC0LG_0LF0RG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18618_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC0RF_0LG0RB_1LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18618_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC0RF_0LG0RE_1LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18618_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC0RG_0LF1LE_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18618_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC0RG_0LF1LE_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18618_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LA_1RC0LF_0RC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=100011 d1=101011 d1a=101 *)
Lemma sbc7_18618_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LE_1RE0LB_0RG---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [1;0;0;0;1;1] [1;0;1;0;1;1] [1;0;1;0;1;0] [1;0;1] [0;0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18618_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LF_0RC0LB_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
