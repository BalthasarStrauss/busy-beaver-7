(* SBC7_7365.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7365) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_7365_00 : ~halts (TM_from_str "1RB1LC_0LA---_0RD1RG_1RA1RE_1RF1LG_0RD0RF_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7365_01 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE1LD_0RG1RF_1RE0RE_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7365_02 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE1LD_1RG1RF_1RE0RE_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_7365_03 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE1RG_1RF1RE_0RA0RG_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100 d1=101 d1a=101 *)
Lemma sbc7_7365_04 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1LE0RC_1LF0RG_1RE0LA_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RB_1RE0LC_1RF0LG_1LE0RA_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;0;1] [0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7365_05 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1LD_0RB1RF_0RG0RE_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7365_06 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1LD_0RB1RF_0RG0RE_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7365_07 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1LD_0RB1RF_0RG0RE_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7365_08 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1LD_0RB1RF_0RG0RE_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7365_09 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1LD_0RB1RF_0RG0RE_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7365_10 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1LD_1LC1RF_0RG0RE_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7365_11 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1LD_1RB1RF_0RG0RE_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7365_12 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1LD_1RB1RF_0RG0RE_1RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7365_13 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1LD_1RB1RF_0RG0RE_1RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7365_14 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LB_1RE1LD_1RB1RF_0RG0RE_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
