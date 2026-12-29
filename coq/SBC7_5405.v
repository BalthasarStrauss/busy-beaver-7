(* SBC7_5405.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5405) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_00 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RB_0LB1RG_0RE0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_01 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RD_0LB1RG_0RG---_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5405_02 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0LB0RA_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_03 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0RB0RA_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_04 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0RF0LE_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5405_05 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0RF0LE_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_06 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0RF0LE_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_07 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0RF0LE_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_08 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0RF0LE_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_09 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0RF0LE_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_10 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0RF0LE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_11 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0RF0LE_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_12 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0RF0LE_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_13 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0RF0LE_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5405_14 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RG_0LB---_0RF0LE_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
