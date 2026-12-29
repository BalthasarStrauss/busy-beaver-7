(* SBC7_5630.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5630) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB1LC_1LA0LB_1RA1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_01 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB1LC_1LA0LE_1RA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB1LC_1LA0LE_1RA1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_03 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB1LC_1LA0LE_1RA1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5630_04 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE0RD_0RB1LC_1LA0RG_1RA0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LB_1RA0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_06 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LB_1RA0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_07 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LB_1RA1RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_08 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LB_1RA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_09 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LB_1RD0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_10 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LB_1RD0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_11 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LB_1RD1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LB_1RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_13 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LB_1RD1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5630_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LE1RA_0RB1LC_1LA0LB_1RD1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
