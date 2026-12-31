(* SBC7_11650.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11650) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_11650_00 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LB_1LE0RD_1RF0LC_1RB0RG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_11650_01 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LB_1LE0RD_1RF0LC_1RB0RG_---1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_11650_02 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LB_1LE0RD_1RF0LC_1RB1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;1;0] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110101 d1=110100 d1a=1 *)
Lemma sbc7_11650_03 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LB_1LE0RG_1RF0LC_1RB1RG_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;0;1;0;1] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_11650_04 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LE_0RA1LF_1LC0RB_1RA1LG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010 d1=011 d1a=- *)
Lemma sbc7_11650_05 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LE_0RA1LG_1RF0RB_0LG---_1RA1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_11650_06 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0LG_0LE0LD_1RF0LC_1LC---_0RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD0RG_0RE0RD_1LF0RC_1RC---_0LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011111 d1=011101 d1a=0111 *)
Lemma sbc7_11650_07 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RA_0LA1LC_1LE1LF_0LC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD0LA_0RA1RC_1RE1RF_0RC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;1;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110111 d1=010111 d1a=- *)
Lemma sbc7_11650_08 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RA_0LA1LG_1LE1LF_0LC0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD0LA_0RA1RG_1RE1RF_0RC0RG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [0;1;0;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_11650_09 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RD_0RA---_0LF0LE_1LG1RF_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_11650_10 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RD_0RA0LB_1LA0LF_1LC1LG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11650_11 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RD_0RA0RF_1LA0LF_1LC1LG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11650_12 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RD_0RA1LD_1LA0LF_1LC1LG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11650_13 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RD_0RA1LG_1LA0LF_1LC1LG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_11650_14 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD0RD_0RA1RC_1LA0LF_1LC1LG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
