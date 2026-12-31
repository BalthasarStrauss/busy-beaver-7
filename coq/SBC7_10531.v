(* SBC7_10531.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10531) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_10531_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE0LD_1LA1LE_1RF0LG_0RB0RA_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_10531_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE0LD_1LA1LG_1RF0LB_0RB0RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10531_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE0LD_1RE1LC_1RA0RF_0RG---_0LC0LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10531_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE0LD_1RE1LC_1RA1RF_0RG---_0LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_10531_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE0LD_1RE1LC_1RA1RF_0RG---_0LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10531_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE0LD_1RE1LC_1RA1RF_1LG---_0LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10531_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE0LD_1RE1LC_1RA1RF_1RG---_0LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10531_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE0LD_1RE1LC_1RA1RF_1RG---_0LC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10531_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE0LD_1RE1LC_1RA1RF_1RG---_0LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10531_09 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE0LD_1RE1LC_1RA1RF_1RG---_1LC0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10531_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LE0LD_1RE1LC_1RA1RF_1RG---_1LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_10531_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LG0LD_1LA1LE_1RF0LB_0RB0RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_10531_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LG0LD_1LA1LG_1RF0LB_0RB0RA_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_10531_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA0LD_1LE0LG_0LF0LD_0RC1RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=011011 d1a=01 *)
Lemma sbc7_10531_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RA0LD_1LE1LF_1RD1RC_1LC0LG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A E (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1] [0;1;1] 15000%N. Qed.
