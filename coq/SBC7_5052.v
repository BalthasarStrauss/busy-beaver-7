(* SBC7_5052.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5052) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_00 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_0LG1LC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_01 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_0LG1LC_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_02 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_04 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_05 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_06 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_07 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_08 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_09 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_11 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_12 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_13 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5052_14 : ~halts (TM_from_str "1RB0RB_1RC1RA_1RD0LF_0RE1LD_1LB1LA_1LG1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
