(* SBC7_13943.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13943) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13943_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LE_0LA---_0RF0LG_0LB1RA_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13943_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LE_0LA---_0RF0LG_0LG1RA_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13943_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LE_0LA---_0RF0LG_1LD1RA_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_13943_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LE_1RA0RF_1RF1LA_1LB1RD_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13943_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LF_0LA1RG_0RC0LB_0LD1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13943_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LG_0LA---_0RF0LG_0LB1RA_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13943_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_0LF0LG_0RB0RD_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_13943_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_0LF0LG_0RB1RB_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_13943_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_0RF0LG_0LB1LB_0RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13943_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA---_0RF1LG_1LD0RA_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_13943_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LF_1RC0LB_0RD1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_13943_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LF_1RC1LD_0LB0RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [0;1] [1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;1;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13943_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0RA_0RF1LE_0LB1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13943_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0RA_0RF1LE_1LD1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13943_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0RA_0RF1LE_1LG1RD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
