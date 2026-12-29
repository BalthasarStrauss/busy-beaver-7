(* SBC7_6994.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6994) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_00 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LD---_1LG1LA_1LC1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_01 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LD---_1LG1RA_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LD---_1LG1RA_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_03 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LD---_1LG1RC_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LD---_1LG1RC_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LD---_1LG1RF_0LF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LD---_1LG1RF_0LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LD1RA_1LG---_1LC1LD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LE0LF_1LG---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_09 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LE0LF_1LG---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_10 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LF---_1LG0LF_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_11 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LF---_1LG0LF_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_12 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LF---_1LG1LC_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_13 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_0LF---_1LG1LC_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6994_14 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_1RE0LF_1LD---_0LG1LA_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
