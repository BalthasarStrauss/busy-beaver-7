(* SBC7_6985.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6985) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_00 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_01 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_03 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_09 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LA_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_10 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_11 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LF_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_12 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_13 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6985_14 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF1RG_0LE1LG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
