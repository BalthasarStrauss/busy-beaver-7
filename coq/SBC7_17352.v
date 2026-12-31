(* SBC7_17352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17352_00 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD0RA_1RG0LE_1LD1LF_0RD---_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17352_01 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD0RD_0LF0RE_1LC0RF_1LA1RC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C F [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17352_02 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RD_0RF0LE_1LD1LC_1RB1LA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D D A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17352_03 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RD_0RF0LE_1LD1LC_1RB1LF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D D A [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_17352_04 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD0RG_1RE0LF_0LD---_1LB1LC_1RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;0;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101 d1=100 d1a=- *)
Lemma sbc7_17352_05 : ~halts (TM_from_str "1RB1RG_1RC1RA_1RD1LF_0LE0RA_1LC1RE_1LD0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [1] [1] [1] [1;0;1] [1;0;0] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17352_06 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RA_0RB1RE_1LF0LC_1LD0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17352_07 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RA_0RB1RE_1LF0LC_1LG0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_17352_08 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RA_0RG1RE_1LF0LC_1LG0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17352_09 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD---_0LF0RE_0RA0LC_1RE1RC_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17352_10 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD---_1LF0RE_0RA0LC_1RF0RA_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17352_11 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_0LA1LE_1LB0RF_0LF0LC_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17352_12 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RA_1LA1LE_1RB0RF_---0LC_1LE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17352_13 : ~halts (TM_from_str "1RB1RG_1RC1RC_0LC0LD_---1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17352_14 : ~halts (TM_from_str "1RB1RG_1RC1RC_0LD---_1LF0LE_---1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
