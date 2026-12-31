(* SBC7_11679.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11679) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11679_00 : ~halts (TM_from_str "1RB1RE_0RC1LE_0LD1RG_0LA0RB_1RF0LG_1LE---_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11679_01 : ~halts (TM_from_str "1RB1RE_0RC1LE_0LD1RG_0LA0RB_1RF0LG_1LG---_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11679_02 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD---_1LA0RG_0RD0LF_1RG1LA_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11679_03 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD---_1LA0RG_0RD0LF_1RG1LA_0RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11679_04 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD---_1LA0RG_0RD0LF_1RG1LA_0RA1LA") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11679_05 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD---_1LA1RF_1RC0LF_0RG1LA_0LE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11679_06 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0LG_1LA1RE_1RC0LF_1RC1LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11679_07 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0LG_1LA1RF_0RB0LF_1RC1LA_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11679_08 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0LG_1LE1RF_0LF0LF_1RC1LA_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11679_09 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0RB_1LA1RA_0LG0LF_0LA1LA_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11679_10 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0RB_1LA1RA_0LG0LF_0LA1LA_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_11679_11 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0RB_1LA1RA_0RD0LF_1RF0LG_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11679_12 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0RB_1LA1RA_0RG0LF_0LA1LA_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_11679_13 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0RB_1LA1RA_1LC0LF_0LA0LG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_11679_14 : ~halts (TM_from_str "1RB1RE_0RC1LE_0RD0RB_1LA1RA_1RG0LF_0LA1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.
