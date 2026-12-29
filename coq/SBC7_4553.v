(* SBC7_4553.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4553) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_4553_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_0RE0RC_1RF1LG_0LE---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_01 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_0RE0RC_1RF1LG_1LE---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_0LA---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_0LA---_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_0LA---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_05 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_0LA---_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_06 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_0LE---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_07 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_0LE---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_08 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LA---_0RF1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_09 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LA---_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_10 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LA---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_11 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LA---_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_12 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LA---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_13 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LA---_1RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4553_14 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LB1RD_1RE0RC_1RF0LG_1LE---_1RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
