(* SBC7_1948.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1948) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_1948_00 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA0LE_1LA0RA_1RA0LF_1LA1LG_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_1948_01 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA0LE_1LA0RA_1RA1LF_0RA0LG_---0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_1948_02 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA0LE_1LA0RA_1RA1LF_0RA0LG_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_1948_03 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA0LE_1LA0RA_1RA1LF_0RA1LG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_1948_04 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA0LE_1LA0RA_1RA1LF_0RA1LG_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_1948_05 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA0LG_1LE0RA_0RA0LF_---0LG_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111011 d1=111111 d1a=1111 *)
Lemma sbc7_1948_06 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA0LG_1LE0RA_0RA1LF_---1RA_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1948_07 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LB1LA_1RE0LC_1LA1RF_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1948_08 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LB1LA_1RE0LC_1LA1RF_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1948_09 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LB1LA_1RE0LC_1LA1RF_0RB0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1948_10 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LB1LA_1RE0LC_1LA1RF_0RB0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1948_11 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LB1LA_1RE0LC_1LA1RF_0RB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_1948_12 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LB1LA_1RE0LC_1LA1RF_0RB1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1948_13 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LB1LA_1RE0LC_1LA1RF_0RB1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_1948_14 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LB1LA_1RE0LC_1LD1RF_0RB0RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
