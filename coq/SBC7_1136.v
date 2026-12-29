(* SBC7_1136.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1136) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_1136_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_---0LD_1RE1LF_1RB0RE_0LG0LB_1RA0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1136_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_---0RD_1RF0LE_1LA0RD_1RE0RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1136_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_---1LA_1LC1RE_1RD0RF_0LF0RG_1LE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1136_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LE1LA_0LA1RE_0RF0RG_1RD0LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1136_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LE1LA_0LA1RE_0RF0RG_1RD0LF_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1136_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LE1LA_0LA1RE_0RF0RG_1RD1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1136_06 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LE1LA_1LF1RE_0RF0RG_1RD1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1136_07 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LE1LA_1RA1RE_0RF0RG_1RD1LD_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1136_08 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LE1LA_1RA1RE_0RF0RG_1RD1RA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1136_09 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LF1LA_0LB1RE_1LA0RF_0RG0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1136_10 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LF1LA_0LC1RE_1LA0RF_0RG0RB_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1136_11 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RA0LD_1RE0LF_1RB0RG_1LD1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_1136_12 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RA0LD_1RE0LF_1RB1RG_1LD1RC_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1136_13 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0RD_1RE0LC_1LF0RF_0RC1RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1136_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0RD_1RE0LC_1RC0RF_0RG---_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
