(* SBC7_5446.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5446) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5446_00 : ~halts (TM_from_str "1RB0RC_1RC1LC_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5446_01 : ~halts (TM_from_str "1RB0RC_1RC1LC_0RD0LE_1LE1RG_0LF---_1RC0LC_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5446_02 : ~halts (TM_from_str "1RB0RC_1RC1LC_0RD0LE_1LE1RG_0LF---_1RC0LC_1LB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5446_03 : ~halts (TM_from_str "1RB0RC_1RC1LC_0RD0LE_1LE1RG_0LF---_1RC0LC_1LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_5446_04 : ~halts (TM_from_str "1RB0RC_1RC1LC_0RD0LF_1LE0RG_0LB---_1LE0LG_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_5446_05 : ~halts (TM_from_str "1RB0RC_1RC1LC_0RD0LF_1LE0RG_0LB1RA_0LC1RD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5446_06 : ~halts (TM_from_str "1RB0RC_1RC1LC_0RD1RG_1LE0LF_0LA1LE_1LD---_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5446_07 : ~halts (TM_from_str "1RB0RC_1RC1LC_1LD1RE_0LF1LC_1RG0RA_0LA1LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5446_08 : ~halts (TM_from_str "1RB0RC_1RC1LC_1LD1RF_0LE0RA_0LA1LE_0RG0RA_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5446_09 : ~halts (TM_from_str "1RB0RC_1RC1LC_1LD1RF_0LE0RA_0LA1LE_1RG0RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_5446_10 : ~halts (TM_from_str "1RB0RC_1RC1LC_1RD0LE_1LE0LF_0LC0LB_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_5446_11 : ~halts (TM_from_str "1RB0RC_1RC1LC_1RD0LE_1LE1LF_0LC0LB_1RA0RG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5446_12 : ~halts (TM_from_str "1RB0RC_1RC1LD_0LB1RE_1RC1LC_0RC1RF_0RA0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_5446_13 : ~halts (TM_from_str "1RB0RC_1RC1LD_0LB1RE_1RC1LC_0RC1RF_0RA0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5446_14 : ~halts (TM_from_str "1RB0RC_1RC1LD_0RD---_0LE0RG_1LF0RE_1RD0LE_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
