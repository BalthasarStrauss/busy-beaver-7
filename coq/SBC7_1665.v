(* SBC7_1665.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1665) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_1665_00 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB0LD_1LE1LC_1RF0RA_0LE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_1665_01 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB0LD_1LE1RD_1RF0RA_0LE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_1665_02 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB1LD_0LB1LC_0RF1RG_---1LG_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=101101 d1=111111 d1a=11111 *)
Lemma sbc7_1665_03 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB1LD_0LB1LC_1RF1RG_---0LD_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat C E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1665_04 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB1LD_0RA1LD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1665_05 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB1LD_0RA1LD_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1665_06 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB1LD_0RA1LD_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1665_07 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB1LD_0RA1LD_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1665_08 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB1RD_0RA1LD_1RF0RG_0LC0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1665_09 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB1RD_0RA1LD_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1665_10 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB1RD_0RA1LD_1RF0RG_0RC0RE_---1RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1665_11 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB1RD_0RA1LD_1RF1RG_0LC0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1665_12 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RB1RD_0RA1LD_1RF1RG_0RC0RE_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_1665_13 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD0LD_1LE1LA_1RF0RA_0LE0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1665_14 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD0LD_1LE1RG_0RF0RA_0RD0LB_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
