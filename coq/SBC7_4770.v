(* SBC7_4770.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4770) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4770_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_0RF1RA_0LD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4770_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_0RF1RG_0LD0RA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4770_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_0RF1RG_0LD0RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4770_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_0RF1RG_0LD0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4770_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_0LG1LA_1RD1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4770_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RD0LG_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4770_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RD0LG_1LA1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4770_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RD1LG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4770_08 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RD1LG_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4770_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RD1LG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4770_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RG1LA_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4770_11 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RG1LA_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4770_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF---_1RG1LA_1RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4770_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF0RG_0LE1LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4770_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_1RF0RG_1RB1LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.
