(* SBC7_17343.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17343) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17343_00 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD0RA_0LE1LE_1RB0RF_1LB0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17343_01 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1LA_0LF0LE_1LD0LF_0RB0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17343_02 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1LA_0LF0LE_1LD1RC_0RB0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17343_03 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1LA_0LF0LE_1LD1RE_0RB0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17343_04 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RF_0LF0LE_1LD0LF_0RB0LA_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17343_05 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RF_0LF0LE_1LD1RE_0RB1LA_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_17343_06 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD0LD_0RE0LG_1LF0RA_0LC---_1RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17343_07 : ~halts (TM_from_str "1RB1RG_1RC0RD_1RD1RG_0LD1LE_1LB0LF_---1RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17343_08 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD---_1LF0LE_0LB1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17343_09 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD---_1LF0LE_0LE1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17343_10 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD---_1RA0RE_0LE1LF_1LD0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17343_11 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RA_1RE0LE_0RF1LC_1LC1RD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_17343_12 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RF_0LE1LD_1RF1LE_0RA0LF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17343_13 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD1RF_1LB0LE_0LB1LD_---0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17343_14 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD1RF_1LB0LE_0LB1LD_---0RA_1RA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
