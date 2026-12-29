(* SBC7_6981.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6981) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_00 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1RA_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_01 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1RA_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1RA_0LB1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_03 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1RA_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1RA_0LB1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1RA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1RA_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1RA_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1RA_0RD1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_09 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1RA_0RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_10 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1RG_0LB1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_11 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF---_1LG1RG_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_12 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0LG_0LE1RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_13 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RF_1LC1LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6981_14 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RF_1LC1LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
