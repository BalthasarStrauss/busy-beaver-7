(* SBC7_18932.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18932) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_18932_00 : ~halts (TM_from_str "1RB0RC_1RC0RG_0RD0RC_0LE0RA_0LF0LG_0RB0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C A [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18932_01 : ~halts (TM_from_str "1RB0RC_1RC0RG_0RD1LF_1RE1RB_0LC1LC_0LB0RA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18932_02 : ~halts (TM_from_str "1RB0RC_1RC0RG_1RD1LE_1LA0LE_0LF0RA_1RC0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18932_03 : ~halts (TM_from_str "1RB0RC_1RC1LA_1LD0RG_1RE0LD_0RF1RC_0LC1RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B F [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18932_04 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD1LE_1LC0RF_0LB1RA_0RA1RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18932_05 : ~halts (TM_from_str "1RB0RC_1RC1LB_1RD1LE_1LC0RF_0LB1RA_0RA1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_18932_06 : ~halts (TM_from_str "1RB0RC_1RC1LD_0LB0RG_1LE0RE_0LA0RF_1LC0RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18932_07 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD0LE_1LA0RE_1RA0LF_1LG---_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18932_08 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD0RE_1LB0RF_1LD1RG_---0LE_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18932_09 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD0RE_1LB1RF_1LD1RG_---0LB_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_18932_10 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB0RA_1LA1RE_1LB0LF_0LG0LE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_18932_11 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB0RA_1LA1RE_1LB0LF_0LG0LE_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_18932_12 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB0RA_1LA1RE_1LB0LF_1LG0LE_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_18932_13 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB0RA_1LF1RE_1LB0LE_1RB1LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_18932_14 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB0RA_1LF1RE_1LB0LE_1RE1LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.
