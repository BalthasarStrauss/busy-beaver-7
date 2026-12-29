(* SBC7_6982.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6982) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_00 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RF_1LC1RG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_01 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_0LE1LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_0LE1LA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_03 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_0LE1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_04 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_0LE1LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_05 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_0LE1RA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_06 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_0LE1RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_07 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_0LE1RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_08 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_0LE1RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_09 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_0LE1RA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_10 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_1LC1LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_11 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_1LC1LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_12 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_1LC1LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_13 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_1LC1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6982_14 : ~halts (TM_from_str "1RB1LA_0RC1RC_0RD0RB_0RE0LE_1LF0RG_1LC1LA_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
