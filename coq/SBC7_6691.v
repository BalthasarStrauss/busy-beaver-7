(* SBC7_6691.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6691) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_00 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF0LA_0RE0LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_01 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF0LA_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF0LA_0RE0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF0LA_0RE1LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF0LA_0RE1LB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_05 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF0LA_0RE1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF0LA_0RE1RB_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF0LA_0RE1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6691_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF1LA_0RE0LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF1LA_0RE0RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_6691_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF1LA_0RE1LB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_11 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE0LD_1RF1LA_0RE1RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_12 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_0RA1RF_0LB0RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_13 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_0RA1RF_0LB0RE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_6691_14 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RD0LB_1RE1LD_0RA1RF_0LB0RE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
