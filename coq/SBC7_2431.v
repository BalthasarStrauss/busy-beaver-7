(* SBC7_2431.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2431) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2431_00 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD1RF_0LA1LE_0RA0RA_1RE---_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_2431_01 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD1RF_0LA1LE_0RA0RA_1RE---_1RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2431_02 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD1RF_0LA1LE_1LA0RA_1RE---_---0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_2431_03 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD1RF_0LA1LE_1LA0RA_1RE---_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_2431_04 : ~halts (TM_from_str "1RB0LC_1RC1LG_1LD1RF_1RE1LA_1RF0RB_0RA0RE_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_2431_05 : ~halts (TM_from_str "1RB0LC_1RC1LG_1RD0LE_1LA0RF_1LC0LE_1RG---_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_2431_06 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1RF_1LB0LE_1RG1LD_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_2431_07 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1RG_---0LE_1RA0LF_1LA1LD_0RA1LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2431_08 : ~halts (TM_from_str "1RB0LC_1RC1RA_1RD0RB_1RE0LF_0LD---_0LG1LF_1RG1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2431_09 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_0LF0LE_---1LF_0RA0LG_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2431_10 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_0LF0LE_---1LF_0RA1LG_1RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2431_11 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_0LF0LE_---1LF_0RA1LG_1RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2431_12 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_0LG0LE_---0LF_1LD0RC_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2431_13 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_0LG0LE_---0LF_1LD0RF_1RA1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_2431_14 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_0LG0LE_---1LF_1LG0RB_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.
