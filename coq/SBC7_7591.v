(* SBC7_7591.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7591) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7591_00 : ~halts (TM_from_str "1RB1LC_0RC0RA_1RD1RG_1LE0RB_1RF0LD_1RB1LF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_01 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RE_1RA---_0LA0LG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_02 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RE_1RA---_0LA0LG_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_03 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RE_1RA---_0LA0LG_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_04 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RE_1RA0LG_0LA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_05 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RE_1RA0RG_0LA0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_06 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RE_1RA1LG_0LA0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_07 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RE_1RA1LG_0LA0LE_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_08 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RE_1RA1LG_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_09 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RE_1RA1RG_0LA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_10 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RG_0LF---_0LA0LG_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_11 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RG_1LB---_0LA0LG_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_12 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RG_1RA---_0LA0LG_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_13 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RG_1RA0LC_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7591_14 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD0LF_1LE1RG_1RA1LE_0LA0LE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.
