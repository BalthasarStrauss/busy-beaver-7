(* SBC7_7000.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7000) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_00 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_1LE0RB_1RD0LF_1RC0LD_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_01 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_1LE0RB_1RE0LF_1RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_02 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_1LE0RB_1RE0LF_1RC1LE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_03 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_1LE0RB_1RE0LF_1RC1LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_04 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_1LE0RB_1RE0LF_1RC1LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_05 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_1LE0RB_1RE0LF_1RC1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_06 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_1LE0RB_1RE0LF_1RC1LE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_07 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RG_1LE0RB_1RE0LF_1RC1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_08 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA1LA_0RE0RB_0LF0RG_1LG1RC_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_09 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA1LD_1RE0RB_0LF0RF_1LG0LE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_10 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA1RD_0RE0RB_0LF0RG_1LG1RC_---1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7000_11 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA1RD_1RE0RC_1RF0LG_0LE---_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_12 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA1RF_1LE0RB_1LF1LC_0LA0LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_13 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA1RG_0RE0RB_1RF---_1LC1LC_1LF0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7000_14 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA1RG_1LE0RB_0LF0LF_1RC0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
