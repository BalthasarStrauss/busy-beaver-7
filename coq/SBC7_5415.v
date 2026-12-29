(* SBC7_5415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_5415_00 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RA_1LF1LE_0LF---_0RG1RC_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_5415_01 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RF_---1LE_0LA0LG_0RE0LC_1RF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5415_02 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RF_1RE1LD_1RF1LB_0LG1RA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5415_03 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RF_1RE1LD_1RF1LB_1RG1RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5415_04 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RF_1RE1LD_1RF1LB_1RG1RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5415_05 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB0RF_1RE1LD_1RF1LB_1RG1RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5415_06 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1LG_0LE1LD_1RF1RA_1RE---_0RG0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5415_07 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_0LA1LF_1LG0LC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5415_08 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_0LA1LF_1RG0LC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5415_09 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_0LF1LF_1RG0LC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5415_10 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_0RC1LF_1LG0LC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5415_11 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_0RC1LF_1RG0LC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5415_12 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1LC1LF_1LG0LC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5415_13 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1LC1LF_1RG0LC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5415_14 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LB1RA_---1LE_1LF0RD_1LG0LC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
