(* SBC7_12568.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12568) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12568_00 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD0RG_---1LE_1RA0LF_0LB0LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12568_01 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD0RG_---1LE_1RA1LF_1LB0LG_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=100 d1a=- *)
Lemma sbc7_12568_02 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD0RG_0LE0LD_1LF0LC_0RA0RE_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;0;0] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_12568_03 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD0RG_1LG0LE_1LF0LF_0LC---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;1;0] [0;0;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12568_04 : ~halts (TM_from_str "1RB1RG_1RC1RC_1RD---_0LE0RF_1RF1LD_0RA0LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12568_05 : ~halts (TM_from_str "1RB1RG_1RC1RC_1RD---_0LE0RF_1RF1LD_0RA0LC_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12568_06 : ~halts (TM_from_str "1RB1RG_1RC1RC_1RD0LE_1LC0RF_1LC0LE_1RA0RD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=110 d1=100 d1a=- *)
Lemma sbc7_12568_07 : ~halts (TM_from_str "1RB1RG_1RC1RC_1RD0RE_1LE0RB_1LF0LF_0RA0LD_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0] [1;0;0] [1;1;0] (@nil Sym) [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_12568_08 : ~halts (TM_from_str "1RB1RG_1RC1RC_1RD1RE_1LE0RB_1RA0LF_---0LD_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;1;1;1] [1;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12568_09 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LB---_0LE0RF_1RF1LD_0RA0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12568_10 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LB---_0LE0RF_1RF1LD_0RA0LB_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12568_11 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LB---_0LE1LD_1RF1LD_0RA0RF_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12568_12 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LB---_0LE1LD_1RF1LD_0RA0RF_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12568_13 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LB---_0LE1LD_1RF1LD_0RA0RF_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12568_14 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LB---_0LE1LE_1LF0LD_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
