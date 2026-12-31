(* SBC7_18659.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18659) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18659_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD1RG_1RE0RC_1LA1RC_1RG---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18659_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD---_0LE0RF_1LA1RE_1RD1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18659_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RF_0LE---_1LA1RE_1RG0LC_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18659_03 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RF_0LE---_1LA1RE_1RG0LC_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_18659_04 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LC1RD_0RG1RE_1LA0LD_0RC---_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D B [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=0011 d1a=- *)
Lemma sbc7_18659_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1LA0LE_0RG0LC_1LB0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [0] [1] [1;0;1;1] [0;0;1;1] [0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=011 *)
Lemma sbc7_18659_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RA_1LA0LE_1LB0LC_0RG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [1] [0] [1] [0;1;1;1] [0;1;1;0] [0;0;1;1] [0;1;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_18659_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_0RE0LA_0LC1LA_0RB---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_18659_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_0RE0LA_0LC1LA_0RB---_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_18659_09 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_1RB0LA_0LC1LA_0RB---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18659_10 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_1RF0LE_1LD1RE_1LC0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18659_11 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LD_0RA1LA_1LA0LD_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_18659_12 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1LD_0RA1LA_1LF0LD_0RD1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A D F [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18659_13 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_0RB0LE_1LF1LA_1RC0RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18659_14 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RD_0RB0LE_1LF1LA_1RC1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
