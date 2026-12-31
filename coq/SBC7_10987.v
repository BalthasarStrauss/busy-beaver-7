(* SBC7_10987.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10987) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10987_00 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0LF_0LA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10987_01 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0LF_0LF1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10987_02 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0LF_0LG1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10987_03 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0LF_1RA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=010001 d1=010101 d1a=0101 *)
Lemma sbc7_10987_04 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0RD_0LA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F D (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10987_05 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0RD_0LA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10987_06 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0RD_0LF1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10987_07 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0RD_0LF1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10987_08 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0RD_0LG1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10987_09 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0RD_0LG1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10987_10 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0RD_1RA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_10987_11 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0RF_0LF1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10987_12 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0RG_0LA0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10987_13 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0RG_0LA0RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10987_14 : ~halts (TM_from_str "1RB1RC_0RC0LC_1LD1RE_0LA0RB_0RF0RG_0LA0RB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.
