(* SBC7_11496.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11496) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11496_00 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1RA0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11496_01 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1RA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11496_02 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1RA1RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11496_03 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_0RF0RA_1RA1RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11496_04 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_1RF0RA_1RA0LG_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11496_05 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_1RF0RA_1RA0LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11496_06 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_1RF0RA_1RA1RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11496_07 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LD_1RF0RA_1RA1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11496_08 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LF_0RF0RA_1RA0RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11496_09 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LG_1RA1LF_0RF0RA_1RA0RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11496_10 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LG_1RA1LD_0RF0RA_1RA0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11496_11 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD1LG_1RA1LD_0RF0RA_1RA0LB_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11496_12 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LB_1RA1LD_0RF0RA_0RG---_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11496_13 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LB_1RA1LD_0RF0RA_0RG---_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=01 d1=11 d1a=1 *)
Lemma sbc7_11496_14 : ~halts (TM_from_str "1RB1RE_0LB1LC_1RD0LB_1RA1LD_0RF0RA_0RG---_1LF0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
