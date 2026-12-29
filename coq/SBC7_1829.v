(* SBC7_1829.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1829) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_00 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_0RB0RF_0RB1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_01 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_0RB0RF_0RB1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_02 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_0RB0RF_0RB1LA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_03 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_0RG0RF_0RB1LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_04 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_1LA0RF_0RB1LA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_05 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_1LA0RF_0RB1LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_06 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_1LA0RF_0RB1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_07 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_1LA0RF_0RB1LA_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_08 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_1LA0RF_0RB1LA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_09 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_1LC0RF_0RB1LA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_10 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_1LC0RF_0RB1LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_11 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_1LC0RF_0RB1LA_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_12 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_1RB0RF_0RB0RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_13 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_1RB0RF_0RB0RB_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1829_14 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LA1RC_1RE1RG_1RB0RF_0RB1LA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
