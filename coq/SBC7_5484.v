(* SBC7_5484.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5484) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5484_00 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD0LF_1LE0RE_0RA0LB_0LD1RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5484_01 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD0LG_1LE0RE_0RA0LB_0LD0RC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5484_02 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD0LG_1LE0RE_0RA0LB_0LD1LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_5484_03 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD0LG_1LE0RE_0RA0LB_0LD1RC_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5484_04 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD0RD_1RE1RG_1LB0RF_1LB0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5484_05 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD0RD_1RE1RG_1LB1RF_1LB0LF_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5484_06 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD1LG_0LE1RG_---0LF_0LB1LF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5484_07 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD1LG_1LE0LF_0LG0LB_0LB1RE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5484_08 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD1LG_1LE0LG_---0LB_0LB0RD_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5484_09 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD1LG_1LE0LG_---0LB_0LB1RE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5484_10 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD1LG_1LE0LG_---0RB_0LB0RD_1RF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5484_11 : ~halts (TM_from_str "1RB0RC_1RC1LF_1RD1RG_0LE1RG_---0LF_0LB1LF_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_5484_12 : ~halts (TM_from_str "1RB0RC_1RC1LG_0LD1RE_1LG1LA_0RF---_0RB1RD_1RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5484_13 : ~halts (TM_from_str "1RB0RC_1RC1LG_0RD---_0LE0RG_1LF0RE_1RD0LE_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5484_14 : ~halts (TM_from_str "1RB0RC_1RC1LG_0RD---_0LE0RG_1LF1RA_1RD0LE_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
