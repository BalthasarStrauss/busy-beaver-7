(* SBC7_6992.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6992) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_00 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0RG_1LF0RA_0LE1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_01 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0RG_1LF0RA_0LE1RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0RG_1LF1RA_0LE1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_03 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0RG_1LF1RA_0LE1RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0RG_1LF1RC_0LE1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0RG_1LF1RC_0LE1RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0RG_1LF1RE_0LE1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0RG_1LF1RE_0LE1RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0RG_1LF1RG_0LE1RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_09 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1LC0RE_0LF---_0LG1LA_1LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_10 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1LC0RE_0LF---_0LG1LA_1LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_11 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1LC0RE_0LF---_0LG1LA_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_12 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1LC0RE_0LF---_0LG1LA_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_13 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1LC0RE_0LF---_0LG1LA_1LF1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6992_14 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1LC0RE_0LF---_0LG1LA_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
