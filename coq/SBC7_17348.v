(* SBC7_17348.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17348) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17348_00 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RE_0LB0RF_1RD1LD_0RC1RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_17348_01 : ~halts (TM_from_str "1RB1RG_1RC1LC_0LD0RG_1LE1RD_1RA0LF_---0LC_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A G [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17348_02 : ~halts (TM_from_str "1RB1RG_1RC1LC_0LD1RC_1LF0LE_---1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17348_03 : ~halts (TM_from_str "1RB1RG_1RC1LC_0RD0RA_1RE0LF_1RF0RB_1LD1LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17348_04 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB---_0LE1LD_1RF0RC_0RA0RF_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17348_05 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB---_0LE1LD_1RF0RC_0RA0RF_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17348_06 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB---_1RA0LE_1LF0RG_0LB0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17348_07 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB---_1RA0LE_1LF0RG_0LB0RG_0RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17348_08 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB---_1RA0LE_1LF0RG_0RG0RA_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_17348_09 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB0RA_1LF0LE_1LC0RG_0RF1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_17348_10 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB0RA_1LF0LE_1LC0RG_0RG---_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17348_11 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB0RA_1LF0LE_1LC0RG_1RF1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_17348_12 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB0RA_1LF0LE_1LC0RG_1RG---_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D G [1] [0] [0;1] [0] [1;0;1;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_17348_13 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB0RF_0LE1LD_1RF1LE_0RA0LF_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_17348_14 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB0RF_1RA1RE_1LC0LF_---1LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.
