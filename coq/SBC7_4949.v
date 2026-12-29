(* SBC7_4949.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4949) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_00 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RB_1LB1RF_0RA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_01 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RB_1LB1RG_0RA0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_02 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RB_1LB1RG_0RA0RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_03 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RE_1LB1LG_0RA0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_04 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RE_1LB1RF_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_05 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RE_1LB1RG_0RA0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_06 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE0RG_1LB1RC_0LE0RE_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_07 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LC_1LB---_0RG0RE_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_08 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LC_1LB---_0RG0RE_1LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_09 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LC_1LB0LF_0RA0RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_10 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LC_1LB1LG_0RA0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_11 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LC_1LB1LG_0RA0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_12 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LC_1LB1RC_0LE0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_13 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LC_1LB1RG_0RA0RE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_4949_14 : ~halts (TM_from_str "1RB0RB_0LC1RF_0RA1LD_0LE1LF_1LB1LG_0RA0RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
