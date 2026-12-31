(* SBC7_9869.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9869) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_9869_00 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LE_1RE1RG_0LA0LG_0LE1LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9869_01 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LE_1RE1RG_0LA0LG_0LE1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9869_02 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LE_1RE1RG_0LA0LG_1RA0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_9869_03 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LE_1RE1RG_0LA0RE_0LE1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9869_04 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LE_1RE1RG_0LA1RB_0LE1LF_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9869_05 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LE_1RE1RG_0LA1RB_0LE1LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9869_06 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LG_1LE1RE_0RA---_0LG0LC_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9869_07 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LG_1LE1RE_0RA---_0LG0LC_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9869_08 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LG_1LE1RE_0RA---_0LG0LG_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9869_09 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LG_1LE1RE_0RA---_0LG0LG_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9869_10 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LG_1LE1RE_0RA---_0LG0LG_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9869_11 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LG_1LE1RE_0RA---_0LG0RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9869_12 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LG_1LE1RE_0RA---_0LG0RA_0LA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_9869_13 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LG_1LE1RE_0RA---_0LG0RA_0LA1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_9869_14 : ~halts (TM_from_str "1RB1LF_0RC0RB_0RD0LG_1LE1RE_0RA---_0LG1LB_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.
