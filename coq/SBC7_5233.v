(* SBC7_5233.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5233) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5233_00 : ~halts (TM_from_str "1RB0RC_1LA1RF_---0LD_1LE0RG_1LF1LA_1RD1RA_1RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5233_01 : ~halts (TM_from_str "1RB0RC_1LA1RF_---0LD_1LE0RG_1LF1LA_1RD1RA_1RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5233_02 : ~halts (TM_from_str "1RB0RC_1LA1RF_---0LD_1LE0RG_1LF1LA_1RD1RA_1RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5233_03 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA0RD_1LE---_0LC0RE_1RE0LG_1LE1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5233_04 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA1LD_0LE---_0LF0LG_1RC0LG_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_5233_05 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA1LD_0LE---_0LF0LG_1RC0LG_1RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_5233_06 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA1LD_0LE---_0LF0LG_1RC1RD_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5233_07 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA1LD_0LE---_0LF1LB_1RC0LG_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_5233_08 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA1LD_0LE---_0LF1LB_1RC0LG_1RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5233_09 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA1LD_0LE---_0LF1RE_1RC0LG_1RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_5233_10 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA1LD_0LE---_0LF1RE_1RC0LG_1RG1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_5233_11 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA1LD_0LE0RG_0LF1LD_1RC1RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5233_12 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA1LD_0LE1RD_0LF0LG_1RC1LD_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_5233_13 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA1LD_0LE1RE_0LF0LG_1RC1LD_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_5233_14 : ~halts (TM_from_str "1RB0RC_1LA1RF_0RA1RD_0LE0LC_0LG1LF_1RC0LD_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E C F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.
