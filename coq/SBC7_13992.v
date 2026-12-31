(* SBC7_13992.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13992) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13992_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD---_1LA0RF_1LA1RD_1RE1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E F [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13992_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0LG_0RE---_1LA1RE_1RG1RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_13992_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RE_1LA0RD_1LC0LG_0RC1RC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D E [0] [0] [0;1;1] [0] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13992_03 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC1LD_0LF0LG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat E A F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13992_04 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC1LD_0LG0RE_1LG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13992_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC1LD_0LG0RF_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13992_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC1LD_0LG0RF_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13992_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC1RD_0LF0LG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13992_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA---_0RC1RD_0LG0RG_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_13992_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LE_1RE1LD_0RF0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;1] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;1;0;1] [0;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_13992_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LE_1RE1LD_0RG---_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;1;0;1] [0;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_13992_11 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LE_1RE1LD_0RG---_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;1;0;1] [0;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_13992_12 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LE_1RE1LD_0RG---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0;1] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;1;0;1] [0;1] [0;0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13992_13 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LF_0RC1RD_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13992_14 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA0LF_0RC1RD_0LD0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
