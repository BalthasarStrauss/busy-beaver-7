(* SBC7_11499.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11499) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1RA0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1RA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1RA1RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_0RF0RA_1RA1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_1RF0RA_1RA0LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_1RF0RA_1RA0LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_1RF0RA_1RA1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LG_1RA1LD_1RF0RA_1RA1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD1LF_1RA1LD_0RF0RA_0RG---_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD1LF_1RA1LD_0RF0RA_0RG---_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11499_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD1LG_1RA1LD_0RF0RA_0LC0LB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD1LG_1RA1LD_0RF0RA_0LC0LB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11499_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD1LG_1RA1LD_0RF0RA_1RA0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11499_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD1LG_1RA1LD_0RF0RA_1RA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
