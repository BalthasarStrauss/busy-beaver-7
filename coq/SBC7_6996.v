(* SBC7_6996.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6996) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_00 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_0RE0LF_0RF---_0LF1LG_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_01 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LE_0LD1LF_1LC1LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LF_0LD---_---1LG_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_03 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LF_0LD---_---1LG_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LF_0LD---_1LA1LG_1LC1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LF_0LD---_1LG1LF_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LF_0LD---_1LG1LF_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LF_0LD---_1LG1LF_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LF_0LD---_1LG1LF_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_09 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LF_0LD1RA_---1LG_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_10 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LF_1LD---_1LG1LF_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_11 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LF_1LD---_1LG1LF_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_12 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LF_1LD---_1LG1LF_1RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6996_13 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE0LF_1LD---_1LG1LF_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6996_14 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_1RE1LF_1LD1RG_1LA0LE_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
