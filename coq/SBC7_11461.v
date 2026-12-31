(* SBC7_11461.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11461) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11461_00 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LD1RE_1RF1LC_---0LD_0RA0LG_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11461_01 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LD1RE_1RF1LC_---0LD_0RA1LG_0RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11461_02 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LD1RE_1RF1LC_---0LD_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11461_03 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LD1RE_1RG1LC_---0RF_0LC0RG_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11461_04 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LD1RE_1RG1LC_---0RF_0LC0RG_0RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11461_05 : ~halts (TM_from_str "1RB1RD_1RC1LA_0LD1RE_1RG1LC_---0RF_0LC0RG_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11461_06 : ~halts (TM_from_str "1RB1RD_1RC1LA_1LA---_0RF0LE_1RG1LF_0LE0RG_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11461_07 : ~halts (TM_from_str "1RB1RD_1RC1LA_1LA---_0RF0LE_1RG1LF_0LE0RG_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11461_08 : ~halts (TM_from_str "1RB1RD_1RC1LA_1LD0RD_0RF0LE_0LC0LD_1RA0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11461_09 : ~halts (TM_from_str "1RB1RD_1RC1LA_1LD0RD_0RF0LE_0LC0LD_1RA1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11461_10 : ~halts (TM_from_str "1RB1RD_1RC1LA_1LD0RD_0RF0LE_0LC0LD_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11461_11 : ~halts (TM_from_str "1RB1RD_1RC1LA_1LD0RD_0RF0LE_0LC0LE_1RA0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=010 d1a=- *)
Lemma sbc7_11461_12 : ~halts (TM_from_str "1RB1RD_1RC1LA_1LD0RD_0RF0LE_0LC0LE_1RA1RG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110101 d1=010101 d1a=- *)
Lemma sbc7_11461_13 : ~halts (TM_from_str "1RB1RD_1RC1LB_0LA0RA_0RE0RG_0LF0RC_1LA1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1;0;1] [0;1;0;1;0;1] [1;0;1;0;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11461_14 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD0LF_0LE1RF_0LB0RC_0RA0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.
