(* SBC7_10318.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10318) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10318_00 : ~halts (TM_from_str "1RB1LG_0RC1RC_0RD0LE_1LE0RB_1RF---_1LD1RG_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_10318_01 : ~halts (TM_from_str "1RB1LG_0RC1RC_0RD0RB_1RE1LF_0LD---_1RF0LA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_10318_02 : ~halts (TM_from_str "1RB1LG_0RC1RC_0RD0RB_1RE1LF_1LD---_1RF0LA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10318_03 : ~halts (TM_from_str "1RB1LG_0RC1RC_0RD1RC_1LE0RB_1RF---_1LD1RG_0LA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_10318_04 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0LF_1LE0LB_0LA0LC_0RD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LC_1RD0RF_1RE0RB_0RA0RC_0LD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10318_05 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0LF_1LE1LD_0LA0LC_0RD0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LC_1RD0RF_1RE1RD_0RA0RC_0LD0LA_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_10318_06 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0RB_1RE0LA_0LF---_0LB0LA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_10318_07 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0RB_1RE0LA_0LF---_1RD0LA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_10318_08 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0RB_1RE0LA_0LF---_1RF0LA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_10318_09 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0RB_1RE0LA_0RF0LA_0LG---_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_10318_10 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0RB_1RE0LA_1LE1RF_---1LD_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_10318_11 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0RB_1RE0LA_1LF---_1RD0LA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_10318_12 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0RB_1RE0LA_1LF---_1RF0LA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=01 *)
Lemma sbc7_10318_13 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0RB_1RE1RE_0LF---_1RF0LA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10318_14 : ~halts (TM_from_str "1RB1LG_0RC1RD_0LD1RB_0RE0LF_1LF0LB_0LA---_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC1LD_0RD1LB_0LE0RF_1RF0RB_0RA---_0RD0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
