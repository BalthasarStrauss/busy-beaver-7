(* SBC7_20410.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20410) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20410_00 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1LE_1LE0LF_0LB0RG_0RA---_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20410_01 : ~halts (TM_from_str "1RB1RG_1RC0LC_0RD1RE_1LE1LF_0LB0RC_0RA---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20410_02 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_0RF0LE_1LB1LF_0RB1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20410_03 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_0RG0LE_1LB1LF_0RB---_0LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20410_04 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1RG0LE_---0LF_1LD1RC_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20410_05 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1RG0LE_---0LF_1LD1RF_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20410_06 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD0RA_1RG0LE_---1LF_0RB0LE_0LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20410_07 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1LB_1RF0RE_0RA0LF_1LB1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1110 d1a=11 *)
Lemma sbc7_20410_08 : ~halts (TM_from_str "1RB1RG_1RC0LC_1LD1RC_1RF0RE_0RA0LF_1LB1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20410_09 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD0RA_1RE0LF_0LD1RA_---0LG_1LD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20410_10 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1LE_0LC---_1LF0LC_1RA0RC_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20410_11 : ~halts (TM_from_str "1RB1RG_1RC0LC_1RD1LF_1LE0LF_---0RC_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20410_12 : ~halts (TM_from_str "1RB1RG_1RC0LD_0LB---_0LE1LD_1RF1RG_1RA0RE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20410_13 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD---_1LA1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20410_14 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB---_---1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
