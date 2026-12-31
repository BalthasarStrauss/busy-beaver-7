(* SBC7_14728.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14728) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14728_00 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RA1RE_0RF0RA_1RG0LG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14728_01 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RA1RE_1RF0RA_0RG0LC_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14728_02 : ~halts (TM_from_str "1RB0RD_0LC1RE_0LD1LC_1RA1RE_1RF0RA_1RG0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14728_03 : ~halts (TM_from_str "1RB0RD_0LC1RE_0RE0RD_1LB---_0LF0RA_0LG0RC_1RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14728_04 : ~halts (TM_from_str "1RB0RD_0LC1RE_0RE0RD_1LB---_0LF0RA_0LG0RC_1RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14728_05 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LA0RD_1RE0LE_1LF1RG_---0LG_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14728_06 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LA1RC_0LB1LB_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14728_07 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LA1RC_0LB1LB_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14728_08 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1LB_0RB1LD_1RA0RF_1LB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14728_09 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1RC_0LE0LC_0RA0LF_0RG1RF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14728_10 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1RC_0LE0LC_0RA0LF_1RA1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14728_11 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LD1RC_0LE0LC_0RA1LF_1RA1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D E [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14728_12 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LF1RD_0LE---_0RG1RC_1RA0LB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14728_13 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LF1RD_0LE---_0RG1RC_1RF0LB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14728_14 : ~halts (TM_from_str "1RB0RD_0LC1RE_1LF1RD_0LE---_0RG1RC_1RF0LB_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
