(* SBC7_5216.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5216) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5216_00 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE---_1LA1LG_1RA1RD_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5216_01 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE---_1LA1RG_1RA1RD_0LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5216_02 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE---_1LA1RG_1RA1RD_0LG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5216_03 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE0LB_1LA0LG_1RA0LB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5216_04 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE0LB_1LA0LG_1RA0LE_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5216_05 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE0LB_1LA0LG_1RA0LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5216_06 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE0LB_1LA0LG_1RA1RD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5216_07 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE0LG_1LA1LG_1RA1RD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5216_08 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE0RG_1LA1RG_1RA0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5216_09 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE0RG_1LA1RG_1RA1RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5216_10 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE1RA_1LA0LB_1RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5216_11 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE1RA_1LA0LE_1RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5216_12 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE1RA_1LA0RG_1RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5216_13 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_0LE1RD_1LA0LG_1RA1LG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5216_14 : ~halts (TM_from_str "1RB0RC_1LA0RF_0RB1LD_1RC0LE_1LA0LB_1RA0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
