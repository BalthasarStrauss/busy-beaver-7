(* SBC7_6995.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6995) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_00 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_1LD---_1LG0RA_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_01 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_1LD---_1LG0RA_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_1LD---_1LG1RA_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_03 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_1LD---_1LG1RA_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_1LD---_1LG1RC_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_1LD---_1LG1RC_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_1LD---_1LG1RF_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_1LD---_1LG1RF_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6995_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD1RG_0RE0LE_1LF---_1LC1LA_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_6995_09 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD1RG_0RE0LE_1LF---_1LC1RA_0LG0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_10 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_0RE0LE_1RF1LG_0LD---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_11 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_0RE0LE_1RF1LG_0LD---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_12 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_0RE0LF_0LF---_0LF1LG_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_13 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_0RE0LF_0LF---_0LF1LG_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6995_14 : ~halts (TM_from_str "1RB1LA_0RC1RC_1RD0RB_0RE0LF_0RF---_0LF1LG_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
