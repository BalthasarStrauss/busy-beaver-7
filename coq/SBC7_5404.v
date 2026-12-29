(* SBC7_5404.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5404) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5404_00 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LE_1LB1RG_1RF0LB_0RD0LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5404_01 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LE_1LE1RB_0LB0RF_---1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5404_02 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LE_1LE1RF_0LB0LA_0RG---_1LF1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5404_03 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LE_1LE1RF_0LB0LA_0RG---_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5404_04 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LE_1LE1RF_0LB0LF_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5404_05 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LE_1LE1RF_0LB0RA_1RC0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5404_06 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LE_1LE1RF_0LB0RA_1RC1RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5404_07 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LE_1LE1RF_0LB0RA_1RC1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5404_08 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LE_1LE1RF_0LB1LG_0RE1RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5404_09 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE0LF_0LB---_0RG0RA_1RB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5404_10 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE0LG_0LB---_0RG0RA_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5404_11 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RB_0LB---_0LG0RA_1LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5404_12 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RB_0LB---_0RG0RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5404_13 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RB_0LB0RG_0RE0RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5404_14 : ~halts (TM_from_str "1RB0RC_1RC0LC_0RD1LF_1LE1RB_0LB1RG_0LB0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
