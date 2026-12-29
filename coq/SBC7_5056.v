(* SBC7_5056.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5056) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_00 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_01 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_02 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_04 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_0LF1RA_1LG1LC_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_1RF1RA_0RG1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_12 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_1RF1RA_1LC0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5056_13 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LD_1RF1RA_1RG1LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5056_14 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_1RE1LG_0LC---_0RA1LC_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
