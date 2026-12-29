(* SBC7_6980.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6980) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_00 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG0LD_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_01 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG0LD_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG0LD_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_03 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LA_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6980_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LA_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LA_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LA_0LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LA_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_09 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LA_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_10 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LA_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_11 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LA_0RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_12 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LF_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_13 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LF_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6980_14 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1LF_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
