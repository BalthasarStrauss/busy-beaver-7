(* SBC7_4778.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4778) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4778_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF0RG_1RB1LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_4778_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF0RG_1RB1LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4778_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF0RG_1RC0LE_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4778_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF0RG_1RC1LB_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4778_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF0RG_1RC1LE_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4778_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF1LA_1RC1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4778_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF1RG_0LE1LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4778_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF1RG_0LE1LA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4778_08 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF1RG_1LE1LA_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4778_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF1RG_1RB1LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4778_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF1RG_1RB1LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4778_11 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF1RG_1RB1LA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4778_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF1RG_1RC0LE_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4778_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF1RG_1RC1LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4778_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LC0LD_1RF1RG_1RC1LE_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
