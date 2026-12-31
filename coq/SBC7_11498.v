(* SBC7_11498.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11498) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0LC0RB_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0LC0RB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0RG---_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11498_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0RG---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1LE0LC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1LE1RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1LE1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1RA0LB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1RA0LB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1RA0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1RA0LG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11498_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1RA0LG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11498_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1RA0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.
