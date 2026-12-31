(* SBC7_11180.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11180) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=110010 d1=110110 d1a=1 *)
Lemma sbc7_11180_00 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD1RG_1LE0LG_---0LF_1LA1LD_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD1LG_1RE0RG_---0RF_1RA1RD_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [1;0;1;0;1;0] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_11180_01 : ~halts (TM_from_str "1RB1RC_1RC0RB_1LD0RF_0RD0LE_0LA0LF_1RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11180_02 : ~halts (TM_from_str "1RB1RC_1RC0RC_0LC1RD_0RE0RB_1RF0LE_0LG---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11180_03 : ~halts (TM_from_str "1RB1RC_1RC0RC_0LC1RD_0RE0RB_1RF0LF_1LG---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11180_04 : ~halts (TM_from_str "1RB1RC_1RC0RC_0LC1RD_1RE0RB_0RF0LG_1LC---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11180_05 : ~halts (TM_from_str "1RB1RC_1RC0RC_0LC1RD_1RE0RB_0RF0LG_1LD---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11180_06 : ~halts (TM_from_str "1RB1RC_1RC0RC_0LC1RD_1RE0RB_0RF0LG_1LG---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11180_07 : ~halts (TM_from_str "1RB1RC_1RC0RC_0LC1RD_1RE0RB_1RF0LG_0LE---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11180_08 : ~halts (TM_from_str "1RB1RC_1RC0RC_0LC1RD_1RE0RB_1RF0LG_0LG---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11180_09 : ~halts (TM_from_str "1RB1RC_1RC0RC_0LC1RD_1RE0RB_1RF0LG_1LE---_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11180_10 : ~halts (TM_from_str "1RB1RC_1RC0RC_0LD1RE_---1RE_1RF0RB_1LF0LG_0LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11180_11 : ~halts (TM_from_str "1RB1RC_1RC0RC_0LD1RF_0RB1LE_0LF0LA_1RB0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_11180_12 : ~halts (TM_from_str "1RB1RC_1RC0RC_0LD1RF_0RB1LE_0LF0LA_1RB1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11180_13 : ~halts (TM_from_str "1RB1RC_1RC0RC_0RD1RG_1RE0LD_0LF---_0LA1LF_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_11180_14 : ~halts (TM_from_str "1RB1RC_1RC0RC_0RD1RG_1RE0LE_1LF---_0LA1LF_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
