(* SBC7_11497.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11497) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LB_1RA1LD_0RF0RA_0RG---_1LF1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LB_1RA1LD_0RF0RA_0RG---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LB_1RA1LD_0RF0RA_0RG---_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LB_1RA1LD_0RF0RA_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LB_1RA1LD_0RF0RA_0RG---_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LB_1RA1LD_0RF0RA_1RA0RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LB_1RA1LD_0RF0RA_1RA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LB_1RA1LD_0RF0RA_1RA1RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LF_1RA1LD_0RF0RA_0LG0LB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LF_1RA1LD_0RF0RA_0LG0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0LC0LB_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11497_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0LC0LC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11497_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0LC0LC_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0LC0LE_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11497_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_0LC0LE_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
