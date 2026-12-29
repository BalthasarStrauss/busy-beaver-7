(* SBC7_2206.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2206) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2206_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RG_1RB0RF_0RB1RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2206_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RG_1RB0RF_0RB1RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2206_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LC_1LE1RG_1RB0RF_0RB1RE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2206_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LE_0LE---_0LA0RF_1RG1RA_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_2206_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_0RE0RD_1RF0LE_0RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2206_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LG_1LE1RA_0RD0RF_0RB1RE_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2206_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RD_1LE---_1RG0RF_0RB1RE_1RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2206_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RE_0LE---_1RF1LE_0RA1RG_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_2206_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RE_0RA1RE_1LF0RG_1LC0RB_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_2206_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RE_0RA1RE_1LF1RG_1LC0RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111 d1=110 d1a=11 *)
Lemma sbc7_2206_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RE_0RA1RE_1LF1RG_1LC0RB_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [1;1;0] [1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111 d1=011 d1a=- *)
Lemma sbc7_2206_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RE_0RA1RE_1LF1RG_1LC0RG_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111 d1=011 d1a=01 *)
Lemma sbc7_2206_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0RE_1LC0RF_1LD1RF_---1RG_0RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;1] [0;1;1] [1;1;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2206_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LA_0LE---_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2206_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_1RA1RE_1RF0RF_0LG0RD_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
