(* SBC7_9891.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9891) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9891_00 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0LG_1LE---_1RF0LC_1RA0RF_0RC1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9891_01 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0LG_1LE---_1RF0LC_1RA0RF_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9891_02 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0LG_1LE---_1RF0LC_1RA0RF_1LE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9891_03 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0LG_1LE---_1RF0LC_1RA0RF_1LE0LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9891_04 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0RE_1RE0RC_1RF1RG_1LA0LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9891_05 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0RG_1LE0RB_1RC1LF_0RF0LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9891_06 : ~halts (TM_from_str "1RB1LF_0RC0RE_0LD0RG_1LE0RB_1RC1LF_0RG---_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_9891_07 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD---_1LA0RG_1LD0RD_0LG0RD_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC0LE_0LD---_1RA0LG_1RD0LD_0RG0LD_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_9891_08 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0LE_1RE1RG_0LA0LG_0LE0RB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_9891_09 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0LE_1RE1RG_0LA0LG_0LE0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9891_10 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0RB_0LE0RA_1LD0LF_0LG---_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_9891_11 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0RB_0LE0RA_1LD1RF_0LG---_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9891_12 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0RB_0LE1RA_1LD0LA_0LG---_0LA0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9891_13 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0RB_0LE1RA_1LD0LA_0LG---_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9891_14 : ~halts (TM_from_str "1RB1LF_0RC0RE_0RD0RB_0LE1RA_1LD0LA_0LG---_0LA1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.
