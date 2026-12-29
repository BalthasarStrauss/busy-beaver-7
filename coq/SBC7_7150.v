(* SBC7_7150.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7150) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7150_00 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RG0LD_1LE---_1RB1LG_1LA0RB_0LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7150_01 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RG0LD_1LE---_1RB1LG_1LA0RB_1LC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7150_02 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RG0LD_1RE1LC_1LA1RF_1RC0RE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7150_03 : ~halts (TM_from_str "1RB1LA_1LC1RF_1RG0LD_1RE1LC_1LA1RF_1RC0RE_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7150_04 : ~halts (TM_from_str "1RB1LA_1LC1RG_---1LD_1LE0LB_0LF1LA_0RA1RG_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7150_05 : ~halts (TM_from_str "1RB1LA_1LC1RG_---1LD_1LE0LB_0LF1RA_0RA1RG_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7150_06 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LB1RD_1RF1RE_0RD---_1LA0LA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7150_07 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LB1RD_1RF1RE_0RD---_1RG0LA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7150_08 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LE0LD_1RE1LC_1LF1RA_---1LA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7150_09 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LE0LD_1RE1LC_1LF1RA_---1RA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7150_10 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LE0LD_1RE1LC_1LF1RA_---1RE_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7150_11 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LE0LD_1RE1LC_1RF1RA_---1LA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7150_12 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LE0LD_1RE1LC_1RF1RA_---1LE_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7150_13 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LE1RD_1LF1RE_0RD0LA_1LC---_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7150_14 : ~halts (TM_from_str "1RB1LA_1LC1RG_0LF0LD_1RE0LE_1LF1RB_---1RA_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
